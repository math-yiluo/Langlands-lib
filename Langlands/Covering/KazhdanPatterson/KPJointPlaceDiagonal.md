# Separating the signed diagonal sum by place

For a `SignedWordPair` write $F_t$ and $U_t$ for the ordinary and covering
triangular kernels at the rational diagonal indexed by $t$. For a regular
ordered pair $s$, `placeDiagonalValue` takes the value
$$
B_v(s,g)=a\int W_v(s,x,k)g(x,k)\,d\rho(x)\,d\mu_K(k)
$$
with the corrected weight of `KPJointSplitPlaceAbel`. For a repeated entry
it is $j$ times `jordanPrimitiveMass` at the chosen archimedean place of
the transfer data and zero elsewhere. Assigning the whole scalar value
to that place uses the same place as the defining integral of the
primitive. No limit at a repeated entry is asserted.

The signed contribution `placeDiagonalTerm` is
$$
D_v(t)=n B_v(t,F_t)-B_v(t^n,U_t).
$$
In particular the covering contribution uses the primitive even if $t$
is regular but $t^n$ has repeated entries. For arbitrary complex $a,j$,
`tsum_placeDiagonalTerm` gives
$$
\sum_v\sum_t D_v(t)
 =a\,\mathrm{abelWeightDifference}+n j\,\mathrm{jordanMass}.
$$

The proof combines `finite_placeAbelIntegral` for each regular pair with
a one-place sum in the scalar case. The compact projections of the two
kernel supports on the diagonal group come from `compact_splitAbelKernel`
and `compact_splitCoverAbelKernel`. Their union meets the closed discrete
rational diagonal subgroup in a finite set. Pulling that intersection
back by `rationalDiagonalEquiv` and taking the union of the finite place
supports proves `placeDiagonalTerm_finite` on the product of both index
sets. This justifies exchanging sums and applying `diagonalTerm_hasSum`
from `KPJointSignedDiagonal`.
