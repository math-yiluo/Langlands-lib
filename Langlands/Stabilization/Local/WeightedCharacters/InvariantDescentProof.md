# Invariantization commutes with descent

`invariantDescent` proves `InvariantDescentStatement` in the two settings of
Mœglin–Waldspurger X.4.2, pp. 1184–1186: the compact recursion for the
descended rows, and the formula for the induced invariant row as a sum of
integrals over a height fibre. It uses `leviTriangle` (module
`LeviTriangleProof`) for the product of relative volume factors and
`eq_compactTheta` (module `CompactComparisonProof`) to identify a solution of
the recursion with `CompactSystem.compactTheta`.

## The compact recursion

`recursion_iff_expansion` rewrites the recursion VIII.1.5(1) as the single
expansion with the diagonal term included,

$$
J_g(f)=\sum_{l} I_l(\phi_l^g(f)),
$$

since the diagonal map $\phi_g^g$ is the orbital projection and $\phi_l^g=0$
for $l\nleq g$.

`ConstantTerms.descent_recursion` proves the recursion for the descended rows
in this form. On expanding the descended row on orbital classes with the
expansion of the initial row, the summands for an intermediate Levi $p$ and
a lower Levi $k$ are

$$
d_R^p(m,k)I_k((\phi_p^g(f))_k).
$$

`split_apply` applies the splitting hypothesis when $k\le p\le g$. For
$k\nleq p$ the coefficient vanishes, and for $p\nleq g$ the Levi map vanishes
and there is no $l$ with $p\vee l=g$. In `split_sum` we sum over $p$ first. By
`leviTriangle` the coefficient at $I_k(\phi_k^l(f_l))$ is then $d_R^g(m,l)$
when $k\le l$. The same replacement is valid for $k\nleq l$ since then
$\phi_k^l=0$. Interchanging $k$ and $l$ in the expansion of the initial row
now gives the claimed expansion of the descended test row. `eq_compactTheta`
identifies this solution with the row `CompactSystem.compactTheta` defined
using representatives.

## The fibre integral formula

`integrate_sum` separates the zero weights before using integrability, and
exchanges a finite sum with the integral. This applies to both descended
rows, and identifies the integral of the descended test rows with the induced
test row by the assumed formula for the non-invariant characters.
`integrate_recursion` shows by induction on $g$ that rows satisfying the
recursion pointwise on the fibre, whose test rows integrate to a test row
$J^{\mathrm{ind}}$, integrate to the solution $I^{\mathrm{ind}}$ of the
recursion for $J^{\mathrm{ind}}$. It is applied to the descended rows, which
satisfy the recursion by `ConstantTerms.descent_recursion`. Lift a class to a
test, apply
the recursion on each side, and pass the integral through the subtraction and
the finite sum over proper Levis; each proper-Levi term is identified by the
induction hypothesis. Integrating the descended class rows by `integrate_sum`
then gives the stated sum of fibre integrals.
