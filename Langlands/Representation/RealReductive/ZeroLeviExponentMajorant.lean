import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # A common negative majorant on the complementary split chamber -/

set_option autoImplicit false

noncomputable section

open Metric
open scoped BigOperators

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

private theorem exists_uniform_negative_bound {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V} (hC : IsClosed C)
    (hcone : ∀ (r : ℝ), 0 ≤ r → ∀ X ∈ C, r • X ∈ C)
    (φ : Module.Dual ℝ V) (hφ : ∀ X ∈ C, X ≠ 0 → φ X < 0) :
    ∃ δ > 0, ∀ X ∈ C, φ X ≤ -δ * ‖X‖ := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let S := C ∩ sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left hC
  have hbound : ∃ δ > 0, ∀ X ∈ S, φ X ≤ -δ := by
    by_cases hne : S.Nonempty
    · obtain ⟨X, hX, hmax⟩ :=
        hS.exists_isMaxOn hne φ.continuous_of_finiteDimensional.continuousOn
      have hnorm : ‖X‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hX.2
      have hX₀ : X ≠ 0 := by intro h; simp [h] at hnorm
      exact ⟨-φ X, neg_pos.mpr (hφ X hX.1 hX₀), fun Y hY => by simpa using hmax hY⟩
    · exact ⟨1, zero_lt_one, fun X hX => (hne ⟨X, hX⟩).elim⟩
  obtain ⟨δ, hδ, hbound⟩ := hbound
  refine ⟨δ, hδ, fun X hX => ?_⟩
  by_cases hX₀ : X = 0
  · simp [hX₀]
  have hnorm := norm_pos_iff.mpr hX₀
  have hinv := (inv_nonneg.mpr hnorm.le : 0 ≤ ‖X‖⁻¹)
  have hscaled : ‖X‖⁻¹ • X ∈ S := by
    refine ⟨hcone _ hinv _ hX, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hinv, inv_mul_cancel₀ hnorm.ne']
  have h := hbound _ hscaled
  rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hnorm] at h

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ : ParabolicPair R}

private theorem rootSum_eval_nonneg {H T : P₀.splitPart} (hH : H ∈ P₀.closedPositiveChamber)
    (hT : ∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α T)
    {η : Module.Dual ℝ P₀.splitPart} (hη : η ∈ AddSubmonoid.closure P₀.positiveRoots) :
    0 ≤ η H ∧ (η H = 0 → 0 ≤ η T) := by
  induction hη using AddSubmonoid.closure_induction with
  | mem α hα => exact ⟨hH α hα, hT α hα⟩
  | zero => simp
  | add α β _ _ ha hb =>
    change 0 ≤ α H + β H ∧ (α H + β H = 0 → 0 ≤ α T + β T)
    exact ⟨add_nonneg ha.1 hb.1, fun h => add_nonneg
      (ha.2 (by linarith [hb.1, ha.1])) (hb.2 (by linarith [ha.1, hb.1]))⟩

/-- Strict negativity of the neutral leading exponents on the closed complementary
chamber admits a single real linear majorant that is strictly negative there away
from zero. The same form majorizes all neutral active exponents. -/
def ZeroLeviExponentMajorantStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart),
    H₀ ∈ P₀.closedPositiveChamber →
    ∀ (E : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact)),
      E.HasFiniteLeadingExponents →
      (∀ μ ∈ E.leadingExponents, (μ H₀).re ≤ 0) →
      (∀ μ ∈ E.leadingExponents, (μ H₀).re = 0 →
        ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α T) →
          (∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α T) → (μ T).re < 0) →
      let P := P₀.chamberPointParabolic hmin H₀
      let hle := P₀.chamberPointParabolic_splitPart_le hmin H₀
      let Q := P₀.zeroLeviMinimalPair P hmin hle
      let ι : Q.splitPart →ₗ[ℝ] P₀.splitPart := Submodule.inclusion inf_le_left
      ∃ lam : Module.Dual ℝ Q.splitPart,
        (∀ T ∈ Q.closedPositiveChamber, T ≠ 0 → lam T < 0) ∧
        ∀ ν ∈ E.exponents, (ν H₀).re = 0 →
          ∀ T ∈ Q.closedPositiveChamber, (ν (ι T)).re ≤ lam T

theorem exists_zeroLeviExponentMajorant : ZeroLeviExponentMajorantStatement (R := R) := by
  classical
  intro P₀ hmin H₀ hH₀ E hfin hneutral hstrict P hle Q ι
  let π := P₀.zeroLeviSplitProjection P hmin hle
  have hπ (T : Q.splitPart) : π (ι T) = T := by
    apply Subtype.ext
    change (T : 𝔸) - P.splitProj T = T
    rw [LinearMap.mem_ker.mp T.property.2, sub_zero]
  have hroot (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots) (hz : α H₀ = 0) :
      ∃ β ∈ Q.positiveRoots, β.comp π = α :=
    (P₀.zeroLeviMinimalPositiveRoots P hmin hle α).mp ⟨hα, hz⟩
  have hcomp (T : Q.splitPart) (hT : T ∈ Q.closedPositiveChamber) :
      ∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α (ι T) := by
    intro α hα hz
    obtain ⟨β, hβ, he⟩ := hroot α hα hz
    rw [← he, LinearMap.comp_apply, hπ]
    exact hT β hβ
  have hpos (T : Q.splitPart) (hT : T ∈ Q.closedPositiveChamber) (hT₀ : T ≠ 0) :
      ∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α (ι T) :=
    P₀.exists_positive_vanishingRoot_of_splitProj_eq_zero hmin
      (fun he => hT₀ (Subtype.ext (congrArg (fun X : P₀.splitPart => (X : 𝔸)) he)))
      (LinearMap.mem_ker.mp T.property.2) (hcomp T hT)
  let C := Q.closedPositiveChamber
  have hC : IsClosed C := by
    change IsClosed {T : Q.splitPart | ∀ β ∈ Q.positiveRoots, 0 ≤ β T}
    rw [show {T : Q.splitPart | ∀ β ∈ Q.positiveRoots, 0 ≤ β T} =
      ⋂ β : Q.positiveRoots, {T | 0 ≤ β.val T} by ext T; simp]
    exact isClosed_iInter fun β =>
      isClosed_le continuous_const β.val.continuous_of_finiteDimensional
  have hcone (r : ℝ) (hr : 0 ≤ r) (T : Q.splitPart) (hT : T ∈ C) : r • T ∈ C := by
    intro β hβ
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hr (hT β hβ)
  let I := hfin.1.toFinset.filter fun μ => (μ H₀).re = 0
  let φ (μ : P₀.ComplexDual) : Module.Dual ℝ Q.splitPart :=
    (Complex.reCLM.toLinearMap.comp μ).comp ι
  have hstrict' (μ : P₀.ComplexDual) (hμ : μ ∈ I) (T : Q.splitPart) (hT : T ∈ C)
      (hT₀ : T ≠ 0) : φ μ T < 0 := by
    obtain ⟨hμ, hz⟩ := Finset.mem_filter.mp hμ
    exact hstrict μ (hfin.1.mem_toFinset.mp hμ) hz (ι T) (hcomp T hT) (hpos T hT hT₀)
  choose! d hd hbound using fun μ hμ =>
    exists_uniform_negative_bound hC hcone (φ μ) (hstrict' μ hμ)
  let B := insert 1 (I.image d)
  have hB : B.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := B.min' hB
  have hε : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem B hB) with h | h
    · rw [show ε = 1 from h]
      exact zero_lt_one
    · obtain ⟨μ, hμ, h⟩ := Finset.mem_image.mp h
      rw [show ε = d μ from h.symm]
      exact hd μ hμ
  let r : Module.Dual ℝ Q.splitPart := ∑ β ∈ Q.positiveRoots_finite.toFinset, β
  have hr (T : Q.splitPart) (hT : T ∈ C) (hT₀ : T ≠ 0) : 0 < r T := by
    obtain ⟨α, hα, hz, hαT⟩ := hpos T hT hT₀
    obtain ⟨β, hβ, he⟩ := hroot α hα hz
    rw [← he, LinearMap.comp_apply, hπ] at hαT
    simp only [r, LinearMap.sum_apply]
    exact Finset.sum_pos' (fun γ hγ => hT γ (Q.positiveRoots_finite.mem_toFinset.mp hγ))
      ⟨β, Q.positiveRoots_finite.mem_toFinset.mpr hβ, hαT⟩
  let L := r.toContinuousLinearMap
  let c := ε / (‖L‖ + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨(-c) • r, fun T hT hT₀ => ?_, fun ν hν hν₀ T hT => ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (hr T hT hT₀)
  obtain ⟨μ, hμ, η, hη, rfl⟩ := hfin.2 ν hν
  obtain ⟨hηH, hηT⟩ := rootSum_eval_nonneg hH₀ (hcomp T hT) hη
  change (μ H₀ - Complex.ofReal (η H₀)).re = 0 at hν₀
  rw [Complex.sub_re, Complex.ofReal_re] at hν₀
  have hμ₀ : (μ H₀).re = 0 := by linarith [hneutral μ hμ]
  have hη₀ : η H₀ = 0 := by linarith
  have hμI : μ ∈ I := Finset.mem_filter.mpr ⟨hfin.1.mem_toFinset.mpr hμ, hμ₀⟩
  have hεd : ε ≤ d μ :=
    Finset.min'_le B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨μ, hμI, rfl⟩))
  have hrnorm : r T ≤ (‖L‖ + 1) * ‖T‖ :=
    (le_abs_self (r T)).trans ((L.le_opNorm T).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg T)))
  have hminor : -ε * ‖T‖ ≤ -c * r T := by
    have h := mul_le_mul_of_nonneg_left hrnorm hc.le
    rw [← mul_assoc, show c * (‖L‖ + 1) = ε from div_mul_cancel₀ _ (by positivity)] at h
    linarith
  change (μ (ι T) - Complex.ofReal (η (ι T))).re ≤ -c * r T
  rw [Complex.sub_re, Complex.ofReal_re]
  calc
    _ ≤ φ μ T := sub_le_self _ (hηT hη₀)
    _ ≤ -d μ * ‖T‖ := hbound μ hμI T hT
    _ ≤ -ε * ‖T‖ := mul_le_mul_of_nonneg_right (neg_le_neg hεd) (norm_nonneg T)
    _ ≤ _ := hminor

end Langlands.RealReductive.CoefficientExpansion
