import Langlands.AbelianScheme.CurveNormalizationCoherentSequence
import Langlands.AbelianScheme.CurveNormalizationEtaleSequence
import Langlands.AbelianScheme.CurveSmoothLocusNormalization
import Langlands.AlgebraicGeometry.Picard.ProperPicardTorsionCohomology
import Mathlib.FieldTheory.Finiteness

/-! # The normalization formulas for the Picard torsion of a reduced curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

noncomputable section

namespace Langlands.AbelianScheme

/-- The sum of the numbers of geometric branches minus one on the reduced closed complement. -/
def normalizationBranchSum {X Y : Scheme.{u}} (ν : Y ⟶ X) (V : X.Opens) : ℕ :=
  let I := reducedClosedComplement V
  let Z := I.subscheme
  ∑ᶠ z : Z, (Nat.card (ν.GeometricFiber (Z.algClosurePoint z ≫ I.subschemeι)) - 1)

/-- The relative normalization is an isomorphism upon restriction to the smooth locus. -/
theorem isIso_restrict_fromSmoothLocusNormalization {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation p] [IsLocallyNoetherian X] :
    IsIso (fromSmoothLocusNormalization p ∣_ p.smoothLocus) := by
  let ν := fromSmoothLocusNormalization p
  let h := isPullback_smoothLocusNormalization p
  haveI : IsIso (h.isoPullback.hom ≫ pullback.snd ν p.smoothLocus.ι) := by
    rw [h.isoPullback_hom_snd]
    infer_instance
  haveI : IsIso (pullback.snd ν p.smoothLocus.ι) :=
    (isIso_comp_left_iff h.isoPullback.hom _).mp inferInstance
  exact inferInstanceAs (IsIso ((pullbackRestrictIsoRestrict ν p.smoothLocus).inv ≫
    pullback.snd ν p.smoothLocus.ι))

/-- For a reduced proper curve, the Picard torsion and the arithmetic genus satisfy
normalization formulas with the same connected-component terms. -/
theorem reducedCurvePicardTorsion_normalization_formulas {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X]
    [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    let N := smoothLocusNormalization p
    let ν := fromSmoothLocusNormalization p
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : N.Over (Spec (.of k)) := ⟨ν ≫ p⟩
    let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
    letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
    Module.Finite (ZMod ℓ) T ∧
      (Nat.card (_root_.ConnectedComponents N) + Module.finrank (ZMod ℓ) T =
        Nat.card (_root_.ConnectedComponents X) + normalizationBranchSum ν p.smoothLocus +
          2 * Scheme.arithmeticGenus k N) ∧
      (Scheme.arithmeticGenus k X + Nat.card (_root_.ConnectedComponents N) =
        Scheme.arithmeticGenus k N + Nat.card (_root_.ConnectedComponents X) +
          (coherentNormalizationQuotient ν).finrankH k 0) := by
  let N := smoothLocusNormalization p
  let ν := fromSmoothLocusNormalization p
  let q := ν ≫ p
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : N.Over (Spec (.of k)) := ⟨q⟩
  let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
  letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨hν, hsurj, hdN, hq⟩ := curveSmoothLocusNormalization_properties p hdim
  haveI : IsFinite ν := hν
  haveI : Surjective ν := hsurj
  haveI : Smooth q := hq
  haveI : IsProper q := inferInstanceAs (IsProper (ν ≫ p))
  haveI : IsReduced N := inferInstanceAs (IsReduced p.smoothLocus.ι.normalization)
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  haveI : IsNoetherian N := isNoetherian_of_locallyOfFiniteType q
  haveI : IsCurve p := { krullDim_le_one := hdim }
  haveI : IsIso (ν ∣_ p.smoothLocus) := isIso_restrict_fromSmoothLocusNormalization p
  haveI : IsDominant ν := ⟨ν.surjective.denseRange⟩
  haveI : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let V := p.smoothLocus
  have hV : Dense (V : Set X) := p.dense_smoothLocus_of_perfectField
  obtain ⟨e⟩ := Langlands.AlgebraicGeometry.Picard.nonempty_picardTorsion_addEquiv_constantZModH1 p ℓ hℓ
  have hc := normalizationEtale_card_formula p ν V hV ℓ
  rw [card_sheafH_zero_constantZMod_of_isNoetherian X ℓ,
    card_sheafH_zero_constantZMod_of_isNoetherian N ℓ,
    card_sheafH_one_constantZMod_of_smooth_isProper q hdN ℓ hℓ,
    card_sheafH_zero_normalizationEtaleQuotient p ν V hV ℓ,
    ← Nat.card_congr e.toEquiv] at hc
  change ℓ ^ Nat.card (_root_.ConnectedComponents N) * Nat.card T =
    ℓ ^ Nat.card (_root_.ConnectedComponents X) * ℓ ^ normalizationBranchSum ν V *
      ℓ ^ (2 * Scheme.arithmeticGenus k N) at hc
  have hT : Nat.card T ≠ 0 := by
    intro hz
    have hn := (Fact.out : ℓ.Prime).ne_zero
    simp [hz, hn] at hc
  haveI : Finite T := Nat.finite_of_card_ne_zero hT
  haveI : Module.Finite (ZMod ℓ) T := inferInstance
  rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ) (V := T), Nat.card_zmod,
    ← pow_add, ← pow_add, ← pow_add] at hc
  have hQ := coherentNormalizationQuotient_hasFiniteClosedSupport p ν V hV
    (fun U hU ↦ isIso_app_fromSmoothLocusNormalization p hU)
  have ha := coherentNormalization_arithmeticGenus_formula p ν hQ
  rw [finrankH_zero_unit_of_isProper_reduced p, finrankH_zero_unit_of_isProper_reduced q] at ha
  exact ⟨inferInstance, Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le hc, ha⟩

end Langlands.AbelianScheme
