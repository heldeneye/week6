/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 *
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "ateam",
    /* First member's full name */
    "Harry Bovik",
    /* First member's email address */
    "bovik@cs.cmu.edu",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""};

/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))


#define WSIZE 4
#define DSIZE 8
#define CHUNKSIZE (1<<10)

#define MAX(x,y) ((x)>(y) ? (x):(y))
#define PACK(size,alloc,rf) ((size) | (alloc) | (rf))

#define GET(p) (*(unsigned int *)(p))
#define PUT(p,val) (*(unsigned int *)(p) = (val))

#define GET_SIZE(p) (GET(p) & ~ 0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)
#define REALLOC_FLAG(p) (GET(p) & 0x2)

#define HDRP(bp) ((char *)(bp) - WSIZE)
// #define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)



#define NEXT_BLKP(bp) (((char *)(bp) + GET_SIZE((char*)(bp) - WSIZE)))
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE((char*)(bp) - DSIZE))


static char *heap_listp;
static void *extend_heap(size_t words, size_t rf);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void *malloc_rf(size_t size, size_t rf);



/*
 * mm_init - initialize the malloc package.
 */
int mm_init(void)
{
    if ((heap_listp = mem_sbrk(4*WSIZE)) == (void*) -1){
        return -1;
    }
    
    PUT(heap_listp,0); //alignment padding
    PUT(heap_listp + (1*WSIZE), PACK(DSIZE,1,0)); //prologue header
    PUT(heap_listp + (2*WSIZE), PACK(DSIZE,1,0)); //prologue footer
    PUT(heap_listp + (3*WSIZE), PACK(0,1,0)); //epilogue header
    heap_listp += (2*WSIZE);
    if(extend_heap(CHUNKSIZE/WSIZE, 0) == NULL){
        return -1;
    }

    return 0;
}

/*
 * mm_malloc - Allocate a block by incrementing the brk pointer.
 *     Always allocate a block whose size is a multiple of the alignment.
 */
// void *mm_malloc(size_t size)
// {
//     int newsize = ALIGN(size + SIZE_T_SIZE);
//     void *p = mem_sbrk(newsize);
//     if (p == (void *)-1)
//         return NULL;
//     else
//     {
//         *(size_t *)p = size;
//         return (void *)((char *)p + SIZE_T_SIZE);
//     }
// }


static void *coalesce(void *bp){
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));
   
    if (prev_alloc && next_alloc) {
        return bp;
    }
    else if (prev_alloc && !next_alloc) {
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0,0));
        PUT(FTRP(bp), PACK(size, 0,0));
    }

    else if (!prev_alloc && next_alloc) {
        bp = PREV_BLKP(bp);
        size += GET_SIZE(HDRP(bp));
        PUT(HDRP(bp), PACK(size, 0, 0));
        PUT(FTRP(bp), PACK(size, 0, 0));
    }

    else {
        size+= GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)),PACK(size, 0, 0));
        PUT(FTRP(NEXT_BLKP(bp)),PACK(size, 0, 0));
        bp = PREV_BLKP(bp);
    }
    return bp;

}


static void *extend_heap(size_t words, size_t rf)
{
    char *bp;
    size_t size;
    size_t prev_rf;

    prev_rf = REALLOC_FLAG((char *)mem_heap_hi() + 1 - WSIZE);

    size = (words % 2) ? (words +1)*WSIZE : words*WSIZE;
    
    
    if (rf == 2 && prev_rf == 2){
        if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;    
        PUT(HDRP(bp), PACK(size,0, 0));
        PUT(FTRP(bp), PACK(size,0, 0));
        PUT(HDRP(NEXT_BLKP(bp)), PACK(0,1,2));
    }
    
    if (rf == 0 && prev_rf == 2 ){
    if ((long)(bp = mem_sbrk(size)) == -1)
    return NULL;    
            PUT(HDRP(bp), PACK(size,0, 0));
            PUT(FTRP(bp), PACK(size,0, 0));
            PUT(HDRP(NEXT_BLKP(bp)), PACK(0,1,0));
    }

        if (rf == 0 && prev_rf == 0 ){
    if ((long)(bp = mem_sbrk(size)) == -1)
    return NULL;    
            PUT(HDRP(bp), PACK(size,0, 0));
            PUT(FTRP(bp), PACK(size,0, 0));
            PUT(HDRP(NEXT_BLKP(bp)), PACK(0,1,0));
    }

   if (rf == 2 && prev_rf == 0){
    if ((long)(bp = mem_sbrk(size)) == -1)
    return NULL;    
            PUT(HDRP(bp), PACK(size,0, 0));
            PUT(FTRP(bp), PACK(size,0, 0));
            PUT(HDRP(NEXT_BLKP(bp)), PACK(0,1,2));
    }


    return coalesce(bp);
}

/*
 * mm_free - Freeing a block does nothing.
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));

    PUT(HDRP(bp), PACK(size,0,0));
    PUT(FTRP(bp), PACK(size,0,0));
    
    coalesce(bp);
}


/*
 * mm_realloc - Implemented simply in terms of mm_malloc and mm_free
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t asize;
    size_t copySize;
    size_t newSize;
    size_t curSuc = GET_SIZE(HDRP(ptr)) + GET_SIZE(HDRP(NEXT_BLKP(ptr)));
    size_t preCur = GET_SIZE(HDRP(ptr)) + GET_SIZE(HDRP(PREV_BLKP(ptr)));
    size_t preCurSuc = GET_SIZE(HDRP(ptr)) + GET_SIZE(HDRP(PREV_BLKP(ptr))) + GET_SIZE(HDRP(NEXT_BLKP(ptr)));
    size_t rf;
    

    if (size <= DSIZE) asize = 2*DSIZE;
    else asize = DSIZE * ((size + (DSIZE) + (DSIZE-1)) / DSIZE);

    if (asize <= GET_SIZE(HDRP(ptr))) return ptr;
    
    copySize = GET_SIZE(HDRP(oldptr))  - DSIZE;
    // copySize = *(size_t *)((char *)oldptr - SIZE_T_SIZE);
    
    if (asize > GET_SIZE(HDRP(ptr)) && (asize <= curSuc) && !GET_ALLOC(HDRP(NEXT_BLKP(ptr)))) {
        newSize = curSuc;

        if ((newSize - asize) >= (2*DSIZE)) {
        PUT(HDRP(ptr), PACK(asize, 1, 0));
        PUT(FTRP(ptr), PACK(asize, 1, 0));
        
        PUT(HDRP(NEXT_BLKP(ptr)), PACK(newSize - asize, 0, 0));
        PUT(FTRP(NEXT_BLKP(ptr)), PACK(newSize - asize, 0, 0));
        }

        else {
        PUT(HDRP(ptr), PACK(newSize, 1, 0));
        PUT(FTRP(ptr), PACK(newSize, 1, 0));
        }
        
        return ptr;
    }
    
    if (asize > GET_SIZE(HDRP(ptr)) && (asize <= preCur) && !GET_ALLOC(HDRP(PREV_BLKP(ptr)))) {
        newSize = preCur;
        char * prev_blk = PREV_BLKP(ptr);
        PUT(HDRP(PREV_BLKP(ptr)), PACK(newSize, 1, 0));
        PUT(FTRP(ptr), PACK(newSize, 1, 0));
        
        memmove(PREV_BLKP(ptr), ptr, copySize);

        return (void *)prev_blk;
    }
    
    if (asize > GET_SIZE(HDRP(ptr)) && (asize <= preCurSuc) && !GET_ALLOC(HDRP(PREV_BLKP(ptr))) && !GET_ALLOC(HDRP(NEXT_BLKP(ptr)))) {
        newSize = preCurSuc;
        char * prev_blk = PREV_BLKP(ptr);

        PUT(HDRP(PREV_BLKP(ptr)), PACK(newSize, 1, 0));
        PUT(FTRP(NEXT_BLKP(ptr)), PACK(newSize, 1, 0));

        memmove(PREV_BLKP(ptr), ptr, copySize);
        
        return (void *)prev_blk;
    }
    
    
    rf = 2;
    
    newptr = malloc_rf(size, rf);
    
    if (newptr == NULL) {
        return NULL;
    }

    if (size < copySize){
        copySize = size;
    }

    memcpy(newptr, oldptr, copySize);

    mm_free(oldptr);


    return newptr;
}

void *mm_malloc(size_t size) { return malloc_rf(size, 0); }

void *malloc_rf(size_t size, size_t rf){
    size_t asize; //adjusted block size
    size_t extendsize; //amount to extend if no fit
    char *bp;

    if (size == 0) return NULL;

    if (size <= DSIZE) asize = 2*DSIZE;
    else asize = DSIZE * ((size + (DSIZE) + (DSIZE-1)) / DSIZE);

    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }

    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize/WSIZE, rf)) == NULL)
        return NULL;
    place(bp, asize);
    return bp;
}

static void *find_fit(size_t asize) {
    char *bp;
    char *temp_bp;
    bp = heap_listp;
    temp_bp = NULL;
    
    while (GET_SIZE(HDRP(bp)) != 0) {
        if (GET_ALLOC(HDRP(bp)) == 0 && GET_SIZE(HDRP(bp))>=asize) {

            if (temp_bp == NULL) {
                temp_bp = bp;
            }
            
            if (GET_SIZE(HDRP(bp)) <= GET_SIZE((HDRP(temp_bp)))) {
                temp_bp = bp;
                bp = NEXT_BLKP(bp);
            }

            else bp = NEXT_BLKP(bp);

        }
        else bp = NEXT_BLKP(bp);
    };

    if (temp_bp != NULL) return temp_bp;
    else return NULL;

    // char *bp;
    // bp = heap_listp;
    
    
    // while (GET_SIZE(HDRP(bp)) != 0) {
    //     if (GET_ALLOC(HDRP(bp)) == 0 && GET_SIZE(HDRP(bp))>=asize)
    //        return bp;
    //     else bp = NEXT_BLKP(bp);
    // };
    // return NULL;
}

static void place(void *bp , size_t asize)
{
    size_t cur_size = GET_SIZE(HDRP(bp));

    if ((cur_size - asize) >= (2*DSIZE)) {
        PUT(HDRP(bp), PACK(asize, 1 ,0));
        PUT(FTRP(bp), PACK(asize, 1, 0));
        bp = NEXT_BLKP(bp);
        PUT(HDRP(bp), PACK(cur_size - asize, 0, 0));
        PUT(FTRP(bp), PACK(cur_size - asize, 0, 0));
    }
    else {
        PUT(HDRP(bp), PACK(cur_size, 1, 0));
        PUT(FTRP(bp), PACK(cur_size, 1, 0));
    }
}
