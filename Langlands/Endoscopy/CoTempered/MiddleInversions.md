# The inversions of the split middle block

The reversed shape has sizes $(b,a)$, with $b=r+r$. The refinement splits
its first block into $(r,r)$ and keeps a single block of size $a$ in second
position. Write $x_0,x_1,y$ for the flattened indices of these three blocks.

The coarse transposition has the sole inversion $(0,1)$.
`mem_refinedPermutationInversions_iff` therefore makes the refined inversion
set exactly $\{(x_0,y),(x_1,y)\}$. The proof uses `flattenBlockEquiv` to
recover the two inner indices and to read each smooth block at its original
rank. In particular the second entry in each pair supplies the smooth
contragredient, as encoded by `MiddleInversions.Test`.

For $d=s_0-s_1$, the refined differences are $-1/2+d$ and $1/2+d$. Adding
one for the numerator gives $1/2+d$ and $3/2+d$. `MiddleInversions.unit`
assumes that the coarse inversion has polynomial $Q$ and both fine inversions
have polynomial $P$. The irreducibility and admissibility hypotheses give a
coarse factor system by `inversionPairFactorsExistence`. Expanding the two
products for this system and any supplied fine system gives exactly the four
functions in `MiddleUnit.compare`. This proves `IsRefinementUnit` under the
shift and reversal hypotheses on the two polynomials.
