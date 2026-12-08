import Langlands.BaseChange.WeylDiscriminantRegularity
import Langlands.Shimura.PEL.HarrisNormOneCoefficientIntegrabilityStrictReduction
import Langlands.Shimura.PEL.HarrisRegularCharacterInvariance
import Langlands.Shimura.PEL.HarrisSemisimpleNormalRepresentative
import Langlands.Shimura.Unitary.HarrisCartanHeight

/-! # Character growth from normal conjugacy representatives -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

/-- The absolute Weyl discriminant of a real Harris point depends only on its stable class. -/
theorem harrisAbsoluteWeylDiscriminant_eq_of_isStablyConjugate {g y : G}
    (hgy : IsStablyConjugate D g y) :
    harrisAbsoluteWeylDiscriminant D C g = harrisAbsoluteWeylDiscriminant D C y := by
  unfold harrisAbsoluteWeylDiscriminant
  apply Finset.prod_congr rfl
  intro τ _
  obtain ⟨k, hk⟩ := isConj_iff.mp (isConj_pointMatrixUnitAt_of_isStablyConjugate D C hgy τ)
  rw [← hk, Langlands.BaseChange.weylDiscriminant_conj]

/-- The absolute Weyl discriminant is nonzero precisely on the regular semisimple locus. -/
theorem harrisAbsoluteWeylDiscriminant_ne_zero_iff (g : G) :
    harrisAbsoluteWeylDiscriminant D C g ≠ 0 ↔ IsRegularSemisimple D C g := by
  classical
  simp only [harrisAbsoluteWeylDiscriminant, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, _root_.norm_ne_zero_iff, IsRegularSemisimple]
  exact forall_congr' fun τ => Langlands.BaseChange.complexWeylDiscriminantRegularity
    n (pointMatrixUnitAt D C g τ)

/-- A bound for the discriminant-weighted character on regular norm-one points with
normal distinguished matrices extends to the full regular norm-one locus. -/
def HarrisNormalRepresentativeCharacterGrowthStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsRegularCharacterFunction μ χ Θ →
    ∀ (s M : ℝ), 0 ≤ s → 0 < M →
    (∀ y : G₁, IsRegularSemisimple D C y.val →
      IsStarNormal (pointMatrices D C y.val C.distinguished) →
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C y.val) * ‖Θ y.val‖ ≤
        M * (1 + Real.log (harrisNormOneSquaredHeight D C y)) ^ s) →
    ∀ g : G₁, IsRegularSemisimple D C g.val →
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) * ‖Θ g.val‖ ≤
        (M * (1 + Real.log (n : ℝ)) ^ s) *
          (1 + Real.log (harrisNormOneSquaredHeight D C g)) ^ s

theorem harrisNormalRepresentativeCharacterGrowth :
    HarrisNormalRepresentativeCharacterGrowthStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hPχ hΘ s M hs hM hbound g hg
  obtain ⟨q, hq, hnormal⟩ :=
    harrisSemisimpleNormalRepresentative D C g.val (IsRegularSemisimple.isSemisimple D C hg)
  have hmult : multiplier σ (q⁻¹ * g.val * q) = multiplier σ g.val := by
    rw [map_mul, map_mul, map_inv, hq, inv_one, one_mul, mul_one]
  let y : G₁ := ⟨q⁻¹ * g.val * q, by
    change (multiplier σ (q⁻¹ * g.val * q)) ^ 2 = 1
    rw [hmult]
    exact g.property⟩
  have hgy : IsConj g.val y.val := isConj_iff.mpr ⟨q⁻¹, by
    change q⁻¹ * g.val * (q⁻¹)⁻¹ = q⁻¹ * g.val * q
    rw [inv_inv]⟩
  have hstable := isStablyConjugate_of_isConj D hgy
  have hy : IsRegularSemisimple D C y.val := IsRegularSemisimple.of_isStablyConjugate D C hg hstable
  have hheight : harrisNormOneSquaredHeight D C y ≤ (n : ℝ) * harrisNormOneSquaredHeight D C g :=
    harrisCartanHeightBound n (pointMatrixUnitAt D C g.val C.distinguished)
      (pointMatrixUnitAt D C y.val C.distinguished)
      (isConj_pointMatrixUnitAt_of_isStablyConjugate D C hstable C.distinguished) hnormal
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast D.rank_gt_one.le
  let H (x : G₁) := harrisNormOneSquaredHeight D C x
  have hH (x : G₁) : 1 ≤ H x := one_le_harrisNormOneSquaredHeight D C x
  have hlog : Real.log (H y) ≤ Real.log (n : ℝ) + Real.log (H g) := by
    have hn' := zero_lt_one.trans_le hn
    have hg' := zero_lt_one.trans_le (hH g)
    rw [← Real.log_mul hn'.ne' hg'.ne']
    exact (Real.log_le_log_iff (zero_lt_one.trans_le (hH y)) (mul_pos hn' hg')).mpr hheight
  have hlogn := Real.log_nonneg hn
  have hlogg := Real.log_nonneg (hH g)
  have hlogy := Real.log_nonneg (hH y)
  have hL : 1 + Real.log (H y) ≤ (1 + Real.log (n : ℝ)) * (1 + Real.log (H g)) := by
    nlinarith [mul_nonneg hlogn hlogg]
  rw [harrisAbsoluteWeylDiscriminant_eq_of_isStablyConjugate D C hstable,
    harrisRegularCharacterInvariance D C χ μ hμ P Θ hPχ hΘ hg hgy]
  calc
    _ ≤ M * (1 + Real.log (H y)) ^ s := hbound y hy hnormal
    _ ≤ M * ((1 + Real.log (n : ℝ)) * (1 + Real.log (H g))) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hL hs) hM.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-- For each regular tempered character, the weighted character satisfies a polynomial
logarithmic bound on the regular norm-one points with normal distinguished matrices. -/
def HarrisNormOneTemperedCharacterGrowthOnNormalPointsStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∃ (s M : ℝ), 0 ≤ s ∧ 0 < M ∧ ∀ g : G₁, IsRegularSemisimple D C g.val →
      IsStarNormal (pointMatrices D C g.val C.distinguished) →
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) * ‖Θ g.val‖ ≤
        M * (1 + Real.log (harrisNormOneSquaredHeight D C g)) ^ s

theorem harrisNormOneTemperedCharacterGrowth_of_normalPoints
    (hnormal : HarrisNormOneTemperedCharacterGrowthOnNormalPointsStatement.{u,v,w,h} D C) :
    HarrisNormOneTemperedCharacterGrowthStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ
  obtain ⟨s, M, hs, hM, hbound⟩ := hnormal χ μ hμ P Θ hP hPχ hΘ
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast D.rank_gt_one.le
  have hM' : 0 < M * (1 + Real.log (n : ℝ)) ^ s :=
    mul_pos hM (Real.rpow_pos_of_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hn)) s)
  refine ⟨s, M * (1 + Real.log (n : ℝ)) ^ s, hM', fun g => ?_⟩
  by_cases hg : IsRegularSemisimple D C g.val
  · exact harrisNormalRepresentativeCharacterGrowth D C χ μ hμ P Θ hPχ hΘ s M hs hM hbound g hg
  · have hΔ : harrisAbsoluteWeylDiscriminant D C g.val = 0 := by
      by_contra hne
      exact hg ((harrisAbsoluteWeylDiscriminant_ne_zero_iff D C g.val).mp hne)
    rw [hΔ, Real.sqrt_zero, zero_mul]
    exact mul_nonneg hM'.le (Real.rpow_nonneg
      (add_nonneg zero_le_one (Real.log_nonneg (one_le_harrisNormOneSquaredHeight D C g))) _)

end Langlands.Shimura.KottwitzReal
