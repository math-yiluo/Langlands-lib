# Flat permutations for three blocks

Let \(A,B,C\) be three successive blocks of positive ranks. Flattening either
refinement, \((AB)C\) or \(A(BC)\), gives the ordered three-block shape and
its consecutive numbering. The total ranks are written with the
parentheses of the corresponding refinement.

Write \(s_0=(0,1)\) and \(s_1=(1,2)\) for the adjacent transpositions on the
flattened labels. `blockDiagonalPermutation_firstPair` identifies the swap
inside \(AB\) with \(s_0\). `blockDiagonalPermutation_lastPair` identifies
the swap inside \(BC\) with \(s_1\). Swapping the two coarse blocks of
\(A(BC)\) gives \(s_1s_0\), and swapping those of \((AB)C\) gives \(s_0s_1\).
In both cases the product has two inversions and each transposition has one.

The shape and permutation equalities follow by evaluating the finite
numberings on all three labels. These identities specialize the
`blockDiagonalPermutation` and `refinedPermutation` constructions to the
length-additive factorizations used in induction in stages for intertwining
operators, as in Shahidi, *On Certain L-Functions*, §3.2.
