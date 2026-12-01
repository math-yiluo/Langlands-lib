# The length of the unitary weight part of the ordinary Jacquet module at a regular point

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLengthProof`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`.

The theorem `weakJacquetRegularOrdinaryLength` proves `WeakJacquetRegularOrdinaryLengthStatement`
(module `RationalWeakExpansionRegularOrdinaryLength`), with independent universes `u` (field)
and `uV` (carrier of `π`) and no further hypotheses. The module first reduces the statement to
the irreducibility of the lower induced representations, part 1 of
`LowerInducedRegularStatement` (module `RationalWeakExpansionLowerInducedRegular`). This
reduction is `weakJacquetRegularOrdinaryLength_of_lowerInducedRegular`. The theorem
`lowerInducedRegular` (module `RationalWeakExpansionLowerInducedRegularProof`) then supplies
the irreducibility.

The source is the proof of Proposition V.1.1 of J.-L. Waldspurger, *La formule de Plancherel
pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed
p. 289 (`waldspurger-2003-plancherel`). There the bound for the map `α` is obtained "en
appliquant le Lemme III.3.3". Lemma III.3.3 (printed p. 268) filters the unitary part
`(I_P^G π)^w_{P'}` with graded pieces `I^{M'}_{M'∩s·P}(s π^w_{M∩s⁻¹·P'})`. For `π` square
integrable, Lemma III.3.2 (printed pp. 267–268) leaves only the `s` with `s·M ⊂ M'`, whose
pieces are the irreducible representations `I^{M'}_{M'∩s·P}(sω)`. The Lean proof follows
this route. It counts the pieces by an injection into `W(M'|G|M)`. It does not use the
surjectivity of `α`.

Notation: `M = M_I`, `M' = M_{I'}` are standard Levis with standard parabolics
`P = P_I` and `P' = P_{I'}`. `M(F) = standardLeviPoints i ν (rootSet i ν I)` is a subgroup of
`G(F)`. `eM = leviRationalPointHomeomorph i ν I` identifies the points of the Levi scheme
`Standard.leviScheme i ν (rootSet i ν I)` with `M(F)`. `CM` is the split centre
`rationalLeviSplitCenter I sc`, and `π ⊗ χ` is `unitaryOrbitTwistRepresentative`.

## Auxiliary results

- `length_unitaryWeightPart_standardOrdinaryJacquetObject`. For a smooth representation `ρ`
  of `G(F)`, consider the unitary weight part of the ordinary normalized standard Jacquet
  module `standardOrdinaryJacquetObject ρ` along `P'`, for the compatible split component
  `A` of `M'`. Its module length over `MonoidAlgebra ℂ M'(F)` equals the length of the
  represented unitary Jacquet module `leviUnitaryJacquetModule pₛ' … ρ` of the Levi scheme.
  `standardWeakJacquetComparison` gives an equivalence between the second and the first
  restricted along the Levi-point isomorphism. A surjective change of group preserves
  length (`length_comp_surjective`).
- `nonempty_normalizedInduction_equiv_leviInduction`. For a smooth representation `τ` of
  `M(F)`, normalized induction along the standard decomposition of `P(F)` in `G(F)` is
  equivalent to the represented induction `leviInductionFunctor pₛ lₛ rₛ …` of the pullback
  of `τ` along `eM`. The point images of the represented parabolic, Levi and radical are the
  standard point groups. `normalizedInductionSubgroupCongrEquiv` transports along these
  equalities, and `normalizedInductionEquivOfEquiv` identifies the two inducing
  representations, whose actions agree because the two Levi-point identifications agree.
- `exists_haar_isSquareIntegrableModCenter_pullback_twist`. Assume `π` is square integrable
  modulo `CM` for `mu` and `χ` is a unitary unramified character. Then for some Haar measure
  on the full central quotient of the points of the Levi scheme, the pullback of `π ⊗ χ`
  along `eM` is square integrable modulo the centre.
  - The twist is square integrable modulo `CM`
    (`isSquareIntegrableModCentralSubgroup_unitaryTwist`).
  - It is square integrable modulo the full centre of `M(F)` for the pushforward measure
    `centralSubgroupFullQuotientMeasure`, which is Haar. This uses
    `centralSubgroupFullQuotientMeasure_isHaar` and
    `isSquareIntegrableModCenter_fullQuotientMeasure`; `M(F)` is locally compact and second
    countable, and its compact open subgroups are cofinal.
  - The Haar measure is transported along `centralQuotientCongr eM`, and
    `isSquareIntegrableModCenter_comp_continuousMulEquiv` transfers square integrability to
    the pullback.
- `card_le_card_weylIndex_of_doubleCoset`. Let `z : Idx → G(F)` be a finite family with
  pairwise distinct double cosets `P(F) z Q(F)` (`Q = P_{I'}`). Suppose there are normalizer
  points `n k` with `n k · M · (n k)⁻¹ ⊆ M'` and `(n k)⁻¹ ∈ P(F) z_k Q(F)`. Then `Idx` has at
  most `Nat.card (WeylIndex …)` elements. The map `k ↦ [n k]` into `WeylIndex` is
  injective. If `[n k₁] = [n k₂]` (`weylIndexMk_eq_iff`), then `n k₂ (n k₁)⁻¹` lies in
  `M'(F) ⊆ Q(F)` (`coe_mem_standardParabolicPoints_of_mk_mem`). A direct computation then
  puts `z k₁` and `z k₂` in the same double coset. `WeylIndex` is finite
  (`finite_weylIndex`).

## The reduction

`weakJacquetRegularOrdinaryLength_of_lowerInducedRegular`. Fix all the parameters of
`WeakJacquetRegularOrdinaryLengthStatement`, with `[BorelSpace (M(F) ⧸ CM)]`. Assume that
`LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu` holds for every standard
cocharacter `ζ` of `I`. Then `WeakJacquetRegularOrdinaryLengthStatement … hA` holds.

Proof. Take the hypotheses of the statement: `π` square integrable modulo `CM`, a regular
unitary twist `χ`, the adapted basis, and admissibility. Choose a standard cocharacter `ζ`
of `I` (`standardCocharacter`).

1. By `length_unitaryWeightPart_standardOrdinaryJacquetObject`, the length to be bounded is
   the length of the represented unitary Jacquet module along `P'` of
   `I_P^G(π ⊗ χ)`. By `nonempty_normalizedInduction_equiv_leviInduction` and
   `leviUnitaryJacquetModuleEquivOfEquiv`, it is the same for the represented induction
   `i^G_P ρM`, where `ρM` is the pullback of `π ⊗ χ` along `eM`.
2. `ρM` is square integrable modulo the centre for some Haar measure
   (`exists_haar_isSquareIntegrableModCenter_pullback_twist`). So
   `repLength_leviUnitaryJacquetModule_le_sum_fullPieces` (module
   `TemperedGeometricLengthBound`) gives double-coset representatives `z k`, geometric-lemma
   data `Dg k`, and the bound by the sum of the lengths of the full pieces, those with
   `(Dg k).p'` an isomorphism.
3. For each full piece, `exists_lowerInducedRepresentation_equiv_fullPiece` (module
   `RationalWeakExpansionFullPiece`) gives `n` and `hn` such that the piece is equivalent to
   `lowerInducedRepresentation … n hn π χ`. Part 1 of `LowerInducedRegularStatement` makes
   this irreducible, so the piece has length one (`repLength_eq_one_iff`). The sum is
   therefore the number of full pieces.
4. The same theorem gives normalizer points with `n⁻¹ ∈ P(F) z_k Q(F)`. The representatives
   `z k` have pairwise distinct double cosets. So `card_le_card_weylIndex_of_doubleCoset`
   bounds the number of full pieces by `Nat.card (WeylIndex …)`.

## The theorem

`weakJacquetRegularOrdinaryLength`. Its binders are those of
`WeakJacquetRegularOrdinaryLengthStatement`, in the same order, with the Borel-space instance on
`M(F) ⧸ CM` last. It applies `weakJacquetRegularOrdinaryLength_of_lowerInducedRegular` to
`lowerInducedRegular hG hi hν I I' hζ sc hs π mu`, which proves `LowerInducedRegularStatement`
for every standard cocharacter `ζ` of `I`.
