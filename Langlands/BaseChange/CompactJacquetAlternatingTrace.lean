import Langlands.BaseChange.CompactJacquetCoarseningIntegral

/-! # The alternating compact Jacquet trace in the one-block Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

universe u uV

private theorem sum_refinements_eq_sum_coarsenings {n : ℕ} {M : Type*} [AddCommMonoid M]
    [Fintype (BlockShape n)] [∀ B : BlockShape n, Fintype (BlockRefinement B)]
    (f : BlockShape n → BlockShape n → M) :
    (∑ B : BlockShape n, ∑ S : BlockRefinement B, f B (B.flatten S)) =
      ∑ C : BlockShape n, ∑ B : {B : BlockShape n // B.cuts ⊆ C.cuts}, f B.val C := by
  classical
  calc
    _ = ∑ B : BlockShape n, ∑ C : {C : BlockShape n // B.cuts ⊆ C.cuts}, f B C.val := by
      apply Finset.sum_congr rfl
      intro B _
      exact Fintype.sum_equiv (Aubert.refinementCutsEquiv B) _ _ (fun S => rfl)
    _ = ∑ B : BlockShape n, ∑ C : BlockShape n, if B.cuts ⊆ C.cuts then f B C else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun C : BlockShape n => B.cuts ⊆ C.cuts))
        (by simp) (f B)).symm
    _ = ∑ C : BlockShape n, ∑ B : BlockShape n, if B.cuts ⊆ C.cuts then f B C else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (fun B : BlockShape n => B.cuts ⊆ C.cuts))
        (by simp) (fun B => f B C)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun D : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T D ρ
local notation "AJ" => fun D : BlockShape (n + 1) => kappaNormalizedJacquetEnd D hA
local notation "μ" => orbitalDescentLeviHaar F.Carrier
local notation "fJ" => fun D : BlockShape (n + 1) => kappaParabolicConstantTerm F.Carrier D κ hκ
set_option quotPrecheck false in
local notation "C₀" => (BlockShape.cutEquiv (n + 1)).symm ∅

/-- The alternating obtuse Jacquet trace equals the regular single-slope integral
of the weighted constant term in the one-block Levi. -/
def CompactJacquetAlternatingTraceStatement : Prop :=
  ∀ (hJ : ∀ B, IsAdmissible (ρJ B))
    (Θ : ∀ B : BlockShape (n + 1), B.Levi F.Carrier → ℂ),
    (∀ B, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) (Θ B)) →
    (∀ B : BlockShape (n + 1), IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier))
      (ρJ B).asModule) →
    ∀ f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier),
      (∑' B : BlockShape (n + 1), (-1 : ℂ) ^ B.cuts.card *
        twistedDistribution (μ B) (ρJ B) (hJ B) (AJ B)
          (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet B) (fJ B f))) =
        ∫ m in compactJacquetRegularSingleSlopeLevi C₀, fJ C₀ f m * Θ C₀ m ∂μ C₀

set_option maxHeartbeats 1800000 in
theorem compactJacquetAlternatingTrace : CompactJacquetAlternatingTraceStatement F ρ κ hκ A hA := by
  classical
  intro hJ Θ hΘ hlen f
  let Bs := BlockShape (n + 1)
  let : Fintype Bs := Fintype.ofFinite _
  let (B : Bs) : Fintype (BlockRefinement B) := Fintype.ofFinite _
  let φ (C : Bs) (m : C.Levi F.Carrier) := fJ C f m * Θ C m
  let L (B : Bs) := twistedDistribution (μ B) (ρJ B) (hJ B) (AJ B)
    (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet B) (fJ B f))
  let I (B C : Bs) := (-1 : ℂ) ^ B.cuts.card *
    ∫ m in compactJacquetCoarseningChamber C B, φ C m ∂μ C
  let R (C : Bs) := ∫ m in compactJacquetRegularSingleSlopeLevi C, φ C m ∂μ C
  have hφ (C : Bs) : Integrable (φ C) (μ C) := by
    let : (μ C).IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure F.Carrier C
    simpa only [φ, smul_eq_mul] using
      ((hΘ C).apply_haar (μ C)).1.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ)
        (fJ C f).continuous (fJ C f).hasCompactSupport
  have hL (B : Bs) : (-1 : ℂ) ^ B.cuts.card * L B = ∑ S : BlockRefinement B, I B (B.flatten S) := by
    have hb := compactJacquetFlattenedChamberCutoff F ρ κ hκ A hA hJ Θ hΘ B (hlen B)
      (compactJacquetObtuseDeterminants B) (isClopen_compactJacquetObtuseSet B) f
    change L B = ∑' S : BlockRefinement B,
      ∫ m in compactJacquetCutoffChamber B S (compactJacquetObtuseSet B), φ (B.flatten S) m ∂μ (B.flatten S) at hb
    rw [hb, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    dsimp only [I]
    rw [compactJacquetCutoffChamber_eq_coarseningChamber B S]
  change (∑' B : Bs, (-1 : ℂ) ^ B.cuts.card * L B) = R C₀
  rw [tsum_fintype]
  calc
    _ = ∑ B : Bs, ∑ S : BlockRefinement B, I B (B.flatten S) :=
      Finset.sum_congr rfl (fun B _ => hL B)
    _ = ∑ C : Bs, ∑ B : {B : Bs // B.cuts ⊆ C.cuts}, I B.val C :=
      sum_refinements_eq_sum_coarsenings I
    _ = ∑ C : Bs, if C.cuts = ∅ then R C else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      exact compactJacquetCoarseningIntegral C (μ C) (φ C) (hφ C)
    _ = R C₀ := by
      rw [Finset.sum_eq_single C₀]
      · rw [BlockShape.cuts_cutEquiv_symm, ite_eq_left rfl]
      · intro C _ hC
        apply ite_eq_right
        intro h
        exact hC ((BlockShape.cutEquiv (n + 1)).injective (h.trans
          (BlockShape.cuts_cutEquiv_symm ∅).symm))
      · simp

end Langlands.BaseChange
