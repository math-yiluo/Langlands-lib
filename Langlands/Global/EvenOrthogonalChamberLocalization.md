# Chambers for even special orthogonal groups at finite places

`Langlands.Global.EvenOrthogonalChamberLocalization` works in the namespace
`Langlands.Global.EvenOrthogonalGroupScheme`. It compares the chambers of
`EvenOrthogonalSameLeviIntertwining` with block parabolics in the local matrix
model. Arthur uses parabolics with fixed Levi component in §2.3 of
*The endoscopic classification of representations: orthogonal and symplectic groups*
(2013), p. 80. The comparison identifies the subgroups used in forming the local
intertwining integrals in the tensor product on p. 84 and in (2.3.13)–(2.3.14)
on p. 85. The matrix calculation below derives this comparison.

## Weights on the coordinates

Write \(G=\mathrm{SO}_{2m+2}(d)\), with \(m\) hyperbolic pairs and a binary
plane of Gram matrix \(\operatorname{diag}(2,-2d)\). Take a flag of cuts
`c` without a wing. In the coordinate list of length \(2m+2\), the two
middle coordinates have label zero for `SplitBC.cutLabel .sp c.widen`.
Here `.sp` selects the even length of the list and the combinatorics of the
cuts. The form is the symmetric form of `EvenOrthogonal.MatrixModel`.

The permutation \(\rho\) describing the nonzero entries of the form fixes
both middle coordinates and reverses the other coordinates. For any label
with the same level sets as the standard label, \(\rho(y)\) and the reversal
of \(y\) have the same label. Thus the equation
\(e(\rho(y))+e(y)=0\) is equivalent to self-duality under reversal and
implies that the sum of the weights is zero. The local label is \(\ell=-e\),
since the global parabolic sets entries with \(e(x)<e(y)\) to zero and the
local one sets entries with \(\ell(y)<\ell(x)\) to zero.
`isChamberWeight_iff_isChamberLabel_neg` proves the equivalence of the two
predicates over a field of characteristic different from two, with either
choice of the determinant condition.

## The local parabolic

Over a p-adic field \(F\), `localChamberParabolic F du c lab h` is a
`LeviParabolic` for the standard Levi in \(\mathrm{SO}_{2m+2}(d_u)(F)\).
Its two subgroups are obtained by intersecting the block upper triangular
group and its block unipotent radical with the special orthogonal group.

* `factorClosed_chamber` uses the Gram involution, which preserves both the
  block diagonal subgroup and the block unipotent subgroup because the form
  pairs opposite labels. Uniqueness of the two factors forces each factor
  of a fixed matrix to be fixed. The unipotent factor has determinant one,
  so the Levi factor inherits determinant one.
* `labelLevi_eq` identifies the diagonal subgroup with the standard Levi
  using the equality of level sets. The semidirect decomposition follows
  by restriction from the general linear group. The entry equations are
  closed conditions on the radical.
* `localChamberParabolics` collects this family. `localChamberParabolic_cutLabel`
  identifies its standard member by applying `LeviParabolic.ext_of_eq` to
  the equalities of parabolic subgroups and unipotent radicals. The module
  makes no assertion that this family exhausts `parabolicsWithLevi`.

## Matching the two subgroups

Suppose \(K\) is a number field, \(v\) a finite place, and
\(\varphi:F\simeq K_v\) a topological field isomorphism satisfying
\(\varphi(d_u a^2)=d\). The group isomorphism `scaledPointsHomeomorph`
first conjugates by the diagonal matrix with entry \(a^{-1}\) on the
second coordinate of the binary plane and ones elsewhere. This scales
each off-diagonal entry by a unit and fixes the diagonal entries, so it
preserves every zero condition and identity-block condition. Applying
\(\varphi\) entrywise also preserves and reflects those equations.

`scaledPointsHomeomorph_mem_chamberParabolic_iff` and
`scaledPointsHomeomorph_mem_chamberUnipotent_iff` therefore identify the
images of the local parabolic and radical with the respective groups of
points over \(K_v\). The Levi comparison is
`scaledPointsHomeomorph_mem_standardLevi_iff` in `EvenOrthogonalSpecialCompact`.
These are subgroup comparisons. A change of variables for Haar measures
or a comparison of values of intertwining operators requires further work.
