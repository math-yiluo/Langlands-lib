# Matrix combinations of finite rows of module elements

`moduleRowMul` forms a row of linear combinations from a row of elements
of a module and a matrix over its scalar ring. The finite sum formulas show
that successive combinations multiply the matrices. They also give the
effect of a block matrix on a row indexed by a disjoint union.

If \(uA=v\) and \(vB=u\), applying the upper block unipotent with block \(A\)
to \((u,0)\) gives \((u,v)\). The lower block unipotent with block \(-B\)
then gives \((0,v)\). `moduleRowMul_block_glue` uses a factorization \(TQ=P\)
of this product to show that \((u,0)P\) and \((0,v)Q\) agree. Invertibility
of each factor allows recovery of the original padded row by
`moduleRowMul_inverse`.

These are the module identities in the gluing of finite sets of generators
across a face. [Cartan, exposé 19, §§2–3](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
