# The reflection ε in the full even orthogonal group

`Langlands.Endoscopy.ClassicalTits.Even.epsilon` proves
[`EpsilonStatement`](TitsEvenFull.md) for every p-adic field $F$, every
$m\ge 0$ and every $d\in F^\times$. With $n=m+1$, the theorem identifies
the rational sign change with the middle swap of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.3, p. 141. This is the choice of involution in §1.2, p. 17, used
as the rightmost factor of the determinant $-1$ Tits lift in §1.7, p. 24.

## The rational element and its Levi membership

Use the [matrix model](EvenOrthogonalMatrixModel.md) with coordinates
numbered from zero. The binary plane has coordinates $m,m+1$ and Gram
matrix $\operatorname{diag}(2,-2d)$. Let $D$ change the sign at $m+1$ and
fix all other coordinates. The proof identifies `epsilonMatrix m` entry by
entry with the monomial matrix of the identity permutation and the weights
`planeSign m`. The lemmas `planeSign_mem_ofForm` and `det_planeSign` in
[`EvenOrthogonalNonsplitIwasawaProof`](EvenOrthogonalNonsplitIwasawaProof.md)
apply to every $d$. They give an element $\varepsilon$ of `fullPoints m d`
with matrix $D$ and determinant $-1$. Since $2\ne 0$ in $F$, this excludes
membership in `special m d`. Squaring each diagonal entry gives $D^2=I$,
so $\varepsilon$ has order two.

If the last cut is $m$, `stableFlag` erases the wing. Otherwise the
hypothesis on the flag already says that the wing is absent. In both cases
`basis (stableFlag s)` is the identity. By `SelfDualBlocks.mem_leviSubgroup_iff`,
it suffices to check that entries between distinct cut labels vanish. Such
entries lie off the diagonal of $D$. This proves `mem_fullM_of_epsilonMatrix`.

## The split coordinates and the Tits matrix

Let $K$ be any characteristic-zero field over $F$ and let $r^2=d$ in $K$.
The unit condition on $d$ gives $r\ne 0$. The matrix $D$ has the same formula
under scalar extension. Write $B$ for `wingBasis` at $r$ and $S$ for the
permutation matrix `swapMatrix m`. On the middle pair of a vector, $B$ acts by

$$
(x,y)\longmapsto \left(\frac{x+y}{2},\frac{x-y}{2r}\right).
$$

Swapping $x,y$ fixes the sum and negates the difference. Off this pair all
three matrices act as the identity. Thus $DB=BS$ on every vector, which
proves `epsilonMatrix_mul_wingBasis`. The reading of $\varepsilon$ in
`fullFrame` is consequently $B^{-1}DB=S$.

For $w=$ `swapLast (m + 1)`, the set of flipped indices is the singleton
$\{m\}$, so `outside .even w` holds. The formula for `componentMatrix`
reverses the index $j$ to $2m+1-j$ only for $j=m,m+1$. This gives exactly
$S$ by `componentMatrix_swapLast`. Finally `connectedPart .even w` is
$w\circ w$, the identity. Applying `Pinning.matrix_component` and
`Pinning.matrix_id` from [the pinned matrix proof](TitsPinningProof.md)
gives `matrix .even K w = componentMatrix K .even w`, as required.
