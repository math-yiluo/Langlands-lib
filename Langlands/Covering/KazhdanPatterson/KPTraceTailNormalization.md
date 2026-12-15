# Normalization of the unscaled unit factors almost everywhere

`KPTraceCoverData.TensorAverages` keeps the part of `exists_kpTraceAdelicTensor`
needed to determine the normalizations of the local measures. It requires that
for every pair of families satisfying `kpTraceTensorFactors` there exist two
functions on the split quotients giving a `kpTraceFactoredPair` with the
specified local central averages. The local measures and characters are fixed
across these families.

`TensorAverages.normalized` applies this property to the families of
`exists_tame_tensor`. The last clause of `kpTraceFactoredPair` gives the
values of the local averages on elements with unit determinant outside a
finite set. Evaluating at the identities shows that both original unit tests
have central average one there. This deduction uses no division by a global
test value.

For Borel Haar measures `TensorAverages.unramified` shows that outside a
finite set the linear character is trivial on the central integral subgroup,
the covering character is trivial on the central part of the lifted level,
and both reciprocal volumes in `KPTraceUnitScale` are one. Indeed, the
spherical unit lemmas give the value one on each level. By `centerAverage_mul`
this forces triviality on the central intersection, as proved in
`kpTraceCentralLevelUnit.trivial`. At kernel elements the unit determinant formula
`kpTraceTailUnit_average` also recovers the prescribed coefficient character.
The volume assertions then follow from the two scale lemmas. The argument
does not specify the finite exceptional set.
