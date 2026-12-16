# The polynomial for isolating the longest permutation

This is a combinatorial calculation for the simple-reflection recursion of
`KPSphericalRecursionCriterion`. Let $w_0$ reverse the indices $0,\ldots,n-1$.
At the permutation $p$ of the coordinates of $z$, `Longest.mask` evaluates
\[
  \prod_{a<b}(X_{w_0(b)}-z_a).
\]
If $p\ne w_0$ then $p(w_0(b))<b$ for some $b$, since a permutation preserves
the sum of indices. The product therefore vanishes. At $w_0$ the product is
the Vandermonde $\prod_{a<b}(z_b-z_a)$. This proves `mask_eq`.

`Longest.product` replaces a factor by $qz_b-z_a$ whenever
$p^{-1}(a)<p^{-1}(b)$. A right swap of adjacent indices $i,j$ with
$p(i)<p(j)$ changes just the factor indexed by $(p(i),p(j))$. The identity
`product_swap` compares the two products after cross multiplication, so it
holds at repeated coordinates as well.

For the recursion take `Longest.value` equal to `product` when
$w^{-1}=w_0p$ and zero otherwise. Suppose $\ell(w^{-1})\le\ell(w_0p)$.
For an adjacent left descent $s$ of $w$, `shorter_bound` gives the bound
for $(ps,sw)$ since the two lengths change by one. The value at $(p,sw)$
vanishes by the strict decrease. The conditions for nonzero values at
$(ps,sw)$ and $(p,w)$ coincide and imply $p(i)<p(j)$. Thus `value_step`
is the recursion obtained from `product_swap`. These definitions and the
length argument are internal to the computation of `Longest.average`.
