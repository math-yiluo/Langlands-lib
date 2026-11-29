# The completion at a curve place as a nonarchimedean local field

For fields `k` and `F` in one universe with `[Algebra k F]` and an actual place
`v : AlgebraicCurve.Place k F`, the module
`Langlands.Global.CurvePlaceCompletionLocalField` equips the existing completion
`curvePlaceCompletion v` (the adic completion `v.heightOneSpectrum.adicCompletion F`)
with its intrinsic valuation-theoretic data and proves that it is a nonarchimedean
local field when `F` is a function field over a finite field `k`. The carrier, field
structure, adic valuation, topology and integer ring are the existing ones; the module
introduces no new valuative relation and no new topology.

## The valuative relation

The valuative relation on `curvePlaceCompletion v` is Mathlib's instance on
`HeightOneSpectrum.adicCompletion`, the relation `ValuativeRel.ofValuation` of the
completed adic valuation. `curvePlaceCompletion_valuativeRel_eq` proves, by
definitional unfolding, that this instance equals
`ValuativeRel.ofValuation (Valued.v : Valuation (curvePlaceCompletion v) ℤᵐ⁰)`, the
relation induced by the adic valuation that defines the completion topology and the
integer ring `curvePlaceCompletionIntegers v`. `curvePlaceCompletion_vle_iff` states
the relation itself: `x ≤ᵥ y` holds exactly when `Valued.v x ≤ Valued.v y`. The
instance `curvePlaceCompletion_valued_compatible` records that `Valued.v` is
compatible with the relation.

## Integer rings

`mem_curvePlaceCompletionIntegers_iff_mem_integer` proves that an element of the
completion lies in the adic integer ring `curvePlaceCompletionIntegers v` exactly when it
lies in the intrinsic integer ring `𝒪[curvePlaceCompletion v]`, the integer ring of
`ValuativeRel.valuation`. Both conditions say that the element has valuation at most
one, for two valuations compatible with the same relation. Hence
`curvePlaceCompletionIntegers_toSubring_eq` proves that the two are the same subring of
the completion, and `curvePlaceCompletionIntegerEquiv` is the induced ring equivalence.
`curvePlaceCompletionIntegerEquiv_coe` and `curvePlaceCompletionIntegerEquiv_symm_coe`
show that it and its inverse do not move elements of the completion.

## Residue fields

`curvePlaceValuativeIntegersMap v` sends an element of the original valuation ring
`v.toValuationSubring` to its image in `𝒪[curvePlaceCompletion v]`; by
`curvePlaceValuativeIntegersMap_coe` its value in the completion is the image of the
element under `algebraMap F (curvePlaceCompletion v)`.

`curvePlaceValuativeResidueEquiv v : v.ResidueField ≃+* 𝓀[curvePlaceCompletion v]`
composes the published comparison `curvePlaceCompletionResidueEquiv v` of the original
residue field with the residue field of `curvePlaceCompletionIntegers v` and the residue
map of `curvePlaceCompletionIntegerEquiv v`. `curvePlaceValuativeResidueEquiv_residue`
and its ring-homomorphism form `curvePlaceValuativeResidueEquiv_comp_residue` prove the
compatibility with reduction: the class of an original integer `a` goes to the class of
`curvePlaceValuativeIntegersMap v a`. `curvePlaceValuativeResidue_natCard` gives the
equality of cardinalities `Nat.card 𝓀[curvePlaceCompletion v] = Nat.card v.ResidueField`.

## The local-field certificate

`curvePlaceCompletion_valuativeRel_isNontrivial` derives nontriviality of the relation
from the nontriviality of the completed adic valuation through
`ValuativeRel.isNontrivial_iff_isNontrivial`.

The instance `curvePlaceCompletion_isNonarchimedeanLocalField` proves
`IsNonarchimedeanLocalField (curvePlaceCompletion v)` for this relation and the existing
completion topology, under `[Finite k]`, compatible `[Algebra (RatFunc k) F]` and
`[IsScalarTower k (RatFunc k) F]`, and `[FunctionField k F]`. It assumes no separability
of `F` over `RatFunc k` and no local-field property. Its three fields are:

- the valuative topology, which is Mathlib's `IsValuativeTopology` instance on
  `HeightOneSpectrum.adicCompletion` for the same relation and the same topology;
- local compactness, which is `curvePlaceCompletion_locallyCompactSpace` of
  `Langlands.Global.FunctionFieldAdelesLocallyCompactProof`, itself derived from the
  finiteness of the residue field of the completion;
- the nontriviality above.

Because the certificate is an instance on the existing topological field, results stated
for an arbitrary `IsNonarchimedeanLocalField` apply to `curvePlaceCompletion v` without
any further choice. For example, Mathlib's instances then give
`Finite 𝓀[curvePlaceCompletion v]`, `IsDiscreteValuationRing 𝒪[curvePlaceCompletion v]`
and `CompactSpace 𝒪[curvePlaceCompletion v]`, and the local Artin map
`Langlands.ClassFieldTheory.Local.Artin.arithmeticFiniteArtin (curvePlaceCompletion v) L`
is defined for every finite abelian extension `L` of the completion.

## Provenance

The module is derived: it composes Mathlib's valuative relation and valuative topology on
adic completions, the published residue comparison
`Langlands.Global.curvePlaceCompletionResidueEquiv` and the published local compactness
`Langlands.Global.curvePlaceCompletion_locallyCompactSpace`. It is the classical fact
that the completion of a global function field at a place is a nonarchimedean local field
whose residue field is the residue field of the place. It makes no assertion about the
absolute-value completions of `F` or about extensions of the completion.
