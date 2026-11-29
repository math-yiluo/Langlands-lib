# Supercuspidal local components at a degree-one place

The module `Langlands.BaseChange.SplitPlaceSupercuspidalComponent` defines the proposition
`SplitPlaceSupercuspidalComponentStatement.{u, v}` and proves it
(`splitPlaceSupercuspidalComponent`). Let `w` be a place of `L` above a place `p` of `K` at which
the completed embedding `K_p → L_w` is bijective. Then supercuspidality of a local realization at
`w` can be read off from its pullback to `GL_{r+1}(K_p)`. This is the situation at a place `p`
that splits completely in `L`. There a test function on `GL_{r+1}(K_p)` detects
supercuspidality through the pulled-back action, while the local components of a cuspidal
representation of `GL_{r+1}` over `L` are representations of `GL_{r+1}(L_w)`.

## Notation

- `K : Type u` and `L : Type v` are number fields with `[Algebra K L]`, `p : FinitePlace K` a
  finite place, `K_p = p.adicCompletion K`.
- `w : FinitePlacesAbove L p` is a place of `L` above `p`, and `L_w = w.1.adicCompletion L`. The
  map `algebraMap K_p L_w` is the continuous completed embedding `FiniteExtension.completionMap`
  (module `Langlands.Global.AdelicFunctoriality.Extension`).
- `A : LocalRealization L (r + 1) w.1` is a local realization: a subspace of automorphic forms
  for `GL_{r+1}` over `L`, stable under `GL_{r+1}(L_w)` (module
  `Langlands.Automorphic.LocalRealization`). Its action is `A.representation`.
- `A.IsSupercuspidal` (module `Langlands.Automorphic.SupercuspidalComponent`) means that `A` is
  irreducible and admissible and that its class lies in the supercuspidal class space.
- `GeneralLinear.IsSupercuspidal ρ` (module `Langlands.Representation.Classification.Supercuspidal`)
  means that `ρ` is admissible and that its Jacquet modules vanish for every proper standard block
  parabolic and all its conjugates.
- `Matrix.GeneralLinearGroup.map (algebraMap K_p L_w) : GL_{r+1}(K_p) →* GL_{r+1}(L_w)` applies
  the embedding to every matrix entry.

## Statement

`SplitPlaceSupercuspidalComponentStatement.{u, v}`: for all `K`, `L`, `p`, `w` such that
`algebraMap K_p L_w` is bijective, every `r` and every local realization `A` at `w`, put
`A' = A.representation ∘ GL_{r+1}(K_p → L_w)`, a representation of `GL_{r+1}(K_p)`. Then

1. `A'` is irreducible if and only if `A` is irreducible;
2. `A` is supercuspidal if and only if `A` is irreducible and `GeneralLinear.IsSupercuspidal A'`.

The theorem `isSupercuspidal_of_cyclicShiftSplit` is the form used at split places. Suppose
`IsCyclicShiftSplit K L K_p σ l` holds (module
`Langlands.TraceFormula.CyclicFieldGlobalizationStatement`), that is, `K_p ⊗_K L` is isomorphic
to `K_p^l` with `σ` acting as the cyclic shift. Then every irreducible `A` at a place `w` above
`p` with `GeneralLinear.IsSupercuspidal A'` is supercuspidal. Bijectivity of `K_p → L_w` comes
from the Library theorem `completionMap_bijective_of_cyclicShiftSplit`.

## Definitions and helper results

- `degreeOneCompletionRingEquiv p w hw : K_p ≃+* L_w` is the ring isomorphism underlying the
  Library's `degreeOneCompletionEquiv`, for the bijectivity hypothesis `hw`. Bijectivity gives
  `finrank K_p L_w = 1` (`Algebra.finrank_eq_one_iff_bijective_algebraMap`).
- `degreeOneGeneralLinearEquiv p w n hw : GL_n(K_p) ≃ₜ* GL_n(L_w)` is the entrywise transport
  `GeneralLinear.fieldEquiv` along it. Both directions are continuous by
  `degreeOneCompletionEquiv_bicontinuous`. Its underlying monoid homomorphism is
  `Matrix.GeneralLinearGroup.map (algebraMap K_p L_w)` (`degreeOneGeneralLinearEquiv_toMonoidHom`).
- `isIrreducible_comp_degreeOne_iff` and `isSupercuspidal_comp_degreeOne_iff` hold for every
  representation `ρ` of `GL_n(L_w)` on a complex vector space. Pulling `ρ` back along
  `GL_n(K_p → L_w)` preserves and reflects irreducibility and `GeneralLinear.IsSupercuspidal`.

## Proofs

- `isIrreducible_comp_degreeOne_iff` is `isIrreducible_comp_continuousMulEquiv_iff` (module
  `Langlands.Representation.CompactCoefficient.GroupTransport`) for
  `degreeOneGeneralLinearEquiv`, rewritten with `degreeOneGeneralLinearEquiv_toMonoidHom`.
- `isSupercuspidal_comp_degreeOne_iff` is `GeneralLinear.isSupercuspidal_comp_fieldEquiv_iff`
  (module `Langlands.VirtualRepresentation.Supercuspidal.FieldTransport`) for the homeomorphic
  field isomorphism `degreeOneCompletionRingEquiv`, rewritten the same way.
- `splitPlaceSupercuspidalComponent`: part 1 is `isIrreducible_comp_degreeOne_iff` for
  `A.representation`. For part 2, `isSupercuspidal_comp_degreeOne_iff` replaces
  `GeneralLinear.IsSupercuspidal A'` by `GeneralLinear.IsSupercuspidal A.representation`. The
  Library theorem `Langlands.Automorphic.LocalRealization.isSupercuspidal_iff_representation`
  (module `Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction`) then says
  that `A.IsSupercuspidal` is equivalent to `A` being irreducible with
  `GeneralLinear.IsSupercuspidal A.representation`.
- `isSupercuspidal_of_cyclicShiftSplit` applies part 2 with the bijectivity from
  `completionMap_bijective_of_cyclicShiftSplit`.

## Provenance

This is internal infrastructure for the auxiliary split places of the globalizations in
Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique non
nulle*, Mém. SMF 124 (2011), II.6.16 (printed pp. 131–132), and Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula*, Annals of Math. Studies 120 (1989),
Chapter 1, §6.3 (printed pp. 54–57). At a place `v` of the base field split in `E`, the
completions of `E` above `v` are copies of `F_v`. A representation of `GL_n(E_w)` is then treated
as a representation of `GL_n(F_v)`, and its supercuspidality is that of the corresponding
representation of `GL_n(F_v)`. This is Henniart–Lemaire II.2.8 (printed pp. 67–69) and II.2.15
(printed pp. 76–77), and Arthur–Clozel, Chapter 1, §5 (printed pp. 48–49). The module records this
for the completed embedding `K_p → L_w`, which is a homeomorphic isomorphism of fields when it is
bijective.
