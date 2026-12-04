# The number field Kazhdan–Patterson cover over the adelic general linear group

The adelic Kazhdan–Patterson covers of `KPNumberFieldAdelicCover` are central extensions of the
restricted product, over all places `v` of a number field `K`, of the local groups
`GL_r(K_v)` with the tame levels `adelicTameLinearLevel`: the integral group `GL_r(𝒪_v)` at the
finite places where the degree `n` is a unit, and the trivial subgroup at the other places. This
module identifies that restricted product, as a topological group, with the general linear
group `AdelicGL K r` of the adele ring of `Langlands.Global`, and composes the projection of the
cover with this identification.

## The restricted product of general linear groups

Let `E i` be topological commutative rings with subrings `O i`, and let `L i` be subgroups of
`GL_r(E i)` equal to the integral subgroup `GeneralLinearGroup.integralSubgroup (Fin r) (O i)`
at almost every index. `AdelicLinearComparison` gives the group isomorphism
`adelicLinearRestrictedEquiv` from `Πʳ i, [GL_r(E i), L i]` to the matrix units over the
restricted-product ring `Πʳ i, [E i, O i]`.

- `continuous_adelicLinearOfRestricted`: the forward map is continuous. Each entry of the
  assembled matrix and of its inverse is a restricted-product map
  (`RestrictedProduct.mapAlong_continuous`), because at almost every index the entries of an
  element of `L i` and of its inverse lie in `O i`. No openness is needed.
- `continuous_adelicLinearToRestricted`: when every `O i` is open, the inverse map is continuous.
  Its target is a topological group because the levels are open at almost every index
  (`RestrictedProduct.isTopologicalGroup_of_eventually_open`), so continuity at the identity
  suffices. The matrices whose entries and inverse entries are integral at every index form an
  open neighbourhood of the identity. On it the map lands in the restricted product taken with
  respect to the principal filter of the set `S` of indices where `L i` is integral; there it is
  continuous coordinate by coordinate, and the inclusion into the cofinite restricted product is
  continuous.
- `adelicLinearRestrictedHomeomorph` packages the two directions as an isomorphism of
  topological groups, with `adelicLinearRestrictedHomeomorph_apply`.

`generalLinearContinuousMulEquiv` turns a ring isomorphism that is a homeomorphism into an
isomorphism of topological general linear groups by applying it to every entry
(`generalLinearContinuousMulEquiv_apply`).

## The number field case

All general linear groups carry the topology of matrix units.

- `kpNumberFieldPlaceIsTopologicalRing` makes every completion `KTheory.placeCompletion K v` a
  topological ring for the completion topology `kpNumberFieldPlaceTopologicalSpace`.
- `isOpen_kpNumberFieldIntegralRings`: the subrings `kpNumberFieldIntegralRings` are open. At a
  finite place the valuation ring is the preimage of the adic integers under the canonical
  homeomorphism `finitePlaceCompletionContinuousMulEquiv` to the adic completion; at an
  infinite place the subring is the whole completion.
- `eventually_adelicTameLinearLevel_eq`: the tame level is the integral group at almost every
  place, because the degree is a unit at almost every finite place.
- `kpNumberFieldAdelicLinearHomeomorph` is the isomorphism of topological groups from the
  restricted product of the `GL_r(K_v)` with the tame levels to `AdelicGL K r`: the comparison
  above followed by the adele ring homeomorphism `kpNumberFieldAdeleHomeomorph` of
  `KPNumberFieldAdelicComparison`, applied entrywise. `kpNumberFieldAdelicLinearHomeomorph_apply`
  describes the matrix entries.
- `kpNumberFieldAdelicLinearHomeomorph_diagonal`: the rational diagonal
  `adelicLinearDiagonal` of the restricted product goes to `AdelicGL.rational K r`, the rational
  points of the adelic group, by `adelicLinearRestrictedEquiv_diagonal` and
  `kpNumberFieldAdeleEquiv_diagonal`.

## The projection of the cover

For any `D : RestrictedProductCocycleData` over the tame levels, with any coefficient group `A`:

- `kpNumberFieldAdelicProjection D` is the projection of the cocycle extension to the restricted
  product followed by `kpNumberFieldAdelicLinearHomeomorph`
  (`kpNumberFieldAdelicProjection_apply`). It is surjective
  (`kpNumberFieldAdelicProjection_surjective`), sends the coefficients to the identity
  (`kpNumberFieldAdelicProjection_inl`), and an element lies in its kernel exactly when it is the
  coefficient given by its first coordinate (`kpNumberFieldAdelicProjection_eq_one_iff`).
- Give the extension the quotient topology `RestrictedProductCocycleData.adelicTopology` of
  `AdelicTopology`. If the local projections are local homeomorphisms and the lifted levels are
  open at almost every place, `kpNumberFieldAdelicProjection_isLocalHomeomorph` shows that the
  projection to `AdelicGL K r` is a local homeomorphism; `kpNumberFieldAdelicProjection_isOpenMap`
  and `kpNumberFieldAdelicProjection_continuous` record that it is open and continuous. These
  hypotheses on the local covers are the inputs of `AdelicTopology`, kept as hypotheses here.

The rational splittings of `KPNumberFieldAdelicCover` project to the rational points:
`kpNumberFieldAdelicProjection_rationalLift` for the cover built from the arithmetic Hilbert
symbol, and `WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift` for the cover built
from the Hilbert symbol of the source. In both cases
`kpNumberFieldAdelicProjection D (s g) = AdelicGL.rational K r g` for the splitting `s` and every
`g ∈ GL_r(K)`.

## Source and provenance

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.2,
pp. 49–51 (PDF pp. 16–18): the adelic cover as a quotient of the restricted product of the local
covers, its projection to the adelic general linear group and its splitting over the rational
points. Registered source `kazhdan-patterson-1984-metaplectic-forms`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

The topological comparison is derived: it uses the restricted-product topology of Mathlib and
the matrix-unit topology of the adele ring, and it follows the proof of
`Langlands.Global.FiniteAdelicGL.restrictedProductEquiv` for the finite adeles.
