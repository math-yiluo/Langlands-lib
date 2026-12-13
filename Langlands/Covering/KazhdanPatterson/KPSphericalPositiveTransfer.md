# Spherical Hecke transfer in positive rank

`HasKPSphericalTransfer` collects the conclusions of
`KPSphericalHeckeTransferStatement` for a fixed cocycle, splitting and pair
of central characters. `kpSphericalPositiveTransfer` proves these conclusions
in rank $m+1$ for any normalized tame cover with the required torus formula.
This isolates the use of the particular Steinberg construction in the
torus formula. The source of the conclusions is Kazhdan–Patterson (1986),
§3, Theorems 3.3 and 3.4.

The proof uses `kpSphericalCartanTransfer` for existence of the two kinds of
coset functions and spanning on the cover. The character identity at the
uniformizer identifies the scalar parameters of the ordinary and covered
spherical models. Their two simple-reflection recursions therefore give
agreement of spherical eigenvalues by `comparison_of_recursion`. The
integral subgroup and its lift are compact and open, so
`IsCartanEigenvalueComparison.of_linear` supplies a linear map matching the
normalized Cartan bases, bijective and multiplicative on the Hecke spaces,
and proves commutativity on the cover.

For an arbitrary dominant diagonal, remove an integral diagonal and a
scalar power of the uniformizer to reach the normalized representative.
The two coset functions then differ from their respective normalized basis
elements by the same scalar, by compatibility of the central characters.
This proves the required prescription for the map on every dominant diagonal.
