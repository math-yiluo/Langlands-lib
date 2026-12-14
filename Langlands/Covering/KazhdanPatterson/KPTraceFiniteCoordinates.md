# Twisted finite coordinates and the adelic outside level

`KPTraceCoverData.traceFiniteMap` starts with the restricted product of all
local covers, replaces the archimedean coordinates by the identity and
applies the quotient homomorphism to the adelic cover. The result belongs
to the finite part by `coverMap_restrictIn_compl_mem_kpFiniteAdelicCover`.

At a finite place, `traceLocalEquiv` identifies the determinant-twisted
coordinates with the original factor. `traceFiniteInclusion` inserts this
factor in the restricted product. The composite with `traceFiniteMap` is
exactly `kpFinitePlaceTwistedAdelicEmbedding`, since restriction to the
finite places fixes a single finite coordinate. Inclusions at distinct
places commute by pointwise multiplication.

At a tame place `traceLocalEquiv_level` identifies the range of the
normalized splitting with the lifted adelic level at that place. To see
this, first compare the determinant twist with the local cocycle of
parameter $c$. The cocycles are equal by their values, and the change of
coordinates preserves both coordinates. After identifying the cocycles,
uniqueness of the normalized splitting in `KPLocalIntegralSplittingProof`
identifies the ranges. The second change of coordinates uses the integral
comparison in `KPFinitePlaceIntegralComparison`.

The elementary restricted product lemmas `kpOutsideLevel_single` and
`kpOutsideLevel_commute_single` give the two relations needed for tests.
A single local level element away from the selected places belongs to the
outside level. Every selected coordinate commutes with the outside level,
since one of the two elements is the identity at each coordinate.
