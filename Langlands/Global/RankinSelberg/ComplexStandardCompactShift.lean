import Langlands.Global.RankinSelberg.ComplexStandardCompactOrbitSynthesis
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Langlands.Representation.Archimedean.ComplexJacquetTorus
import Mathlib.Analysis.Calculus.MeanValue

/-! # Right differences of compact complex standard profiles -/

noncomputable section

open Filter NormedSpace
open scoped Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds

private theorem eventually_norm_le_twice_exp_sub_one :
    ∀ᶠ X : M n in 𝓝 0, ‖X‖ ≤ 2 * ‖exp X - 1‖ := by
  have hd := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M n)).isLittleO.def (c := 1 / 2)
    (by norm_num)
  have hbound : ∀ᶠ X : M n in 𝓝 0, ‖exp X - 1 - X‖ ≤ (1 / 2 : ℝ) * ‖X‖ := by
    simpa only [exp_zero, one_apply_eq_self, sub_zero] using hd
  filter_upwards [hbound] with X hX
  have h : ‖X‖ ≤ ‖exp X - 1‖ + (1 / 2 : ℝ) * ‖X‖ := calc
    ‖X‖ = ‖(exp X - 1) - ((exp X - 1) - X)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖exp X - 1‖ + ‖exp X - 1 - X‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hX
  linarith

private theorem exists_local_skew_log (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : U n, ‖k.val - 1‖ < r →
      ∃ X : M n, star X = -X ∧ exp X = k.val ∧ ‖X‖ ≤ 2 * ‖k.val - 1‖ := by
  let e := expPartialHomeomorph (M n)
  have hzero : (0 : M n) ∈ e.source := zero_mem_expPartialHomeomorph_source (M n)
  have hone : (1 : M n) ∈ e.target := one_mem_expPartialHomeomorph_target (M n)
  have hsource : e.source ∈ 𝓝 (0 : M n) := e.open_source.mem_nhds hzero
  have htarget : e.target ∈ 𝓝 (1 : M n) := e.open_target.mem_nhds hone
  have hstar : Tendsto (star : M n → M n) (𝓝 0) (𝓝 0) := by
    simpa only [star_zero] using (continuous_star.tendsto (0 : M n))
  have hneg : Tendsto (fun X : M n => -X) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : M n))
  have hl : Tendsto e.symm (𝓝 1) (𝓝 (0 : M n)) := by
    simpa only [expPartialHomeomorph_symm_one, e] using (e.continuousAt_symm hone).tendsto
  have hnear : ∀ᶠ k : M n in 𝓝 1, k ∈ e.target ∧ star (e.symm k) ∈ e.source ∧
      -e.symm k ∈ e.source ∧ ‖e.symm k‖ ≤ 2 * ‖exp (e.symm k) - 1‖ := by
    filter_upwards [htarget, (hstar.comp hl).eventually hsource,
      (hneg.comp hl).eventually hsource, hl.eventually eventually_norm_le_twice_exp_sub_one]
      with k hkt hks hkn hkb
    exact ⟨hkt, hks, hkn, hkb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, fun k hk => ?_⟩
  obtain ⟨hkt, hks, hkn, hkb⟩ := hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hk)
  let X := e.symm k.val
  have hX : exp X = k.val := e.right_inv hkt
  refine ⟨X, ?_, hX, by simpa only [X, hX] using hkb⟩
  have hinv : k.val * exp (-X) = 1 := by
    rw [← hX, ← exp_add_of_commute' (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, exp_zero]
  have hkstar : star k.val = exp (-X) := calc
    star k.val = star k.val * (k.val * exp (-X)) := by rw [hinv, mul_one]
    _ = (star k.val * k.val) * exp (-X) := by rw [mul_assoc]
    _ = exp (-X) := by rw [Unitary.star_mul_self_of_mem k.prop, one_mul]
  apply e.injOn hks hkn
  change exp (star X) = exp (-X)
  rw [← star_exp, hX, hkstar]

/-- The real Lie action in a fixed matrix direction on the compact-finite standard module. -/
def standardDirection (ds : List ComplexCharacterData) (X : M n) : Module.End ℂ (V n ds) :=
  complexStandardLie n ds (1 ⊗ₜ[ℝ] X)

private def directionLinear (ds : List ComplexCharacterData) : M n →ₗ[ℝ] Module.End ℂ (V n ds) :=
  ((complexStandardLie n ds).toLinearMap.restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ (M n) 1)

private def skewPart (n : ℕ) : M n →ₗ[ℝ] M n where
  toFun X := (1 / 2 : ℝ) • (X - star X)
  map_add' X Z := by simp only [star_add]; module
  map_smul' c X := by
    simp only [star_smul, star_trivial, ← smul_sub, RingHom.id_apply]
    exact smul_comm _ _ _

private theorem skewPart_star (X : M n) : star (skewPart n X) = -skewPart n X := by
  change star ((1 / 2 : ℝ) • (X - star X)) = -((1 / 2 : ℝ) • (X - star X))
  rw [star_smul, star_trivial, star_sub, star_star, ← smul_neg, neg_sub]

private theorem skewPart_eq_self (X : M n) (hX : star X = -X) : skewPart n X = X := by
  change (1 / 2 : ℝ) • (X - star X) = X
  rw [hX, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- A fixed finite family of skew-Hermitian derivatives and the supremum norm
control the change in a compact standard profile under right translation. -/
def ComplexStandardCompactShiftStatement : Prop :=
  ∀ n : ℕ, ∃ (Γ : Finset (M n)) (C : ℝ), 0 ≤ C ∧
    (∀ X ∈ Γ, star X = -X) ∧
    ∀ (ds : List ComplexCharacterData) (v : V n ds) (x k : U n),
      ‖compactFiniteProfile ds v (x * k) - compactFiniteProfile ds v x‖ ≤
        C * (‖compactFiniteProfile ds v‖ + ∑ X ∈ Γ, ‖compactFiniteProfile ds (standardDirection ds X v)‖) *
          ‖k.val - 1‖

set_option maxHeartbeats 800000 in
theorem complexStandardCompactShift : ComplexStandardCompactShiftStatement := by
  intro n
  classical
  obtain ⟨r, hr, hlog⟩ := exists_local_skew_log n
  let J := Fin (Module.finrank ℝ (M n))
  let basis : Module.Basis J ℝ (M n) := Module.finBasis ℝ (M n)
  let Y (i : J) := skewPart n (basis i)
  let Γ := Finset.univ.image Y
  let W := ∑ i : J, ‖(basis.coord i).toContinuousLinearMap‖
  let C := max (2 * W) (2 / r)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 / r).trans (le_max_right _ _)
  refine ⟨Γ, C, hC, ?_, fun ds v x k => ?_⟩
  · intro X hX
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
    exact skewPart_star (basis i)
  let P := compactFiniteProfile (n := n) ds
  let Q := ∑ X ∈ Γ, ‖P (standardDirection ds X v)‖
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfirst (X : M n) (hX : star X = -X) :
      ‖P (standardDirection ds X v)‖ ≤ W * Q * ‖X‖ := by
    let T : M n →ₗ[ℝ] C(U n, ℂ) := (P.restrictScalars ℝ).comp
      (((LinearMap.applyₗ v) : Module.End ℂ (V n ds) →ₗ[ℂ] V n ds).restrictScalars ℝ |>.comp
        (directionLinear ds))
    have hExpansion : X = ∑ i : J, (basis.coord i X) • Y i := by
      calc
        X = skewPart n X := (skewPart_eq_self X hX).symm
        _ = skewPart n (∑ i : J, (basis.repr X i) • basis i) :=
          congrArg (skewPart n) (basis.sum_repr X).symm
        _ = _ := by simp only [map_sum, map_smul, Module.Basis.coord_apply, Y]
    change ‖T X‖ ≤ W * Q * ‖X‖
    have hTX : T X = ∑ i : J, (basis.coord i X) • T (Y i) := by
      simp only [← map_smul, ← map_sum, ← hExpansion]
    rw [hTX]
    calc
      _ ≤ ∑ i : J, ‖(basis.coord i X) • T (Y i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : J, ‖(basis.coord i).toContinuousLinearMap‖ * ‖X‖ * Q := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        apply mul_le_mul ((basis.coord i).toContinuousLinearMap.le_opNorm X) _ (norm_nonneg _) (by positivity)
        exact Finset.single_le_sum (f := fun Y₀ => ‖P (standardDirection ds Y₀ v)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_image_of_mem Y (Finset.mem_univ i))
      _ = _ := by simp only [← Finset.sum_mul, W]; ring
  change ‖P v (x * k) - P v x‖ ≤ C * (‖P v‖ + Q) * ‖k.val - 1‖
  by_cases hk : ‖k.val - 1‖ < r
  · obtain ⟨X, hX, hXe, hXn⟩ := hlog k hk
    let γ (s : ℝ) := skewExp (s • X) (star_real_smul_of_skew hX s)
    have hγ₁ : γ 1 = k := Subtype.ext (by simpa only [γ, coe_skewExp, one_smul] using hXe)
    have hγ₀ : γ 0 = 1 := skewExp_zero_smul hX
    let ℓ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp P
    have hGK := isComplexGKModule_complexStandardModule n ds
    have hd (s : ℝ) : HasDerivAt (fun t => P v (x * γ t))
        (P (standardDirection ds X v) (x * γ s)) s := by
      simpa only [ℓ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply,
        compactFiniteProfile_rep, P, standardDirection, γ] using hasDerivAt_skewExp hGK hX ℓ v s
    have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hd s).hasDerivWithinAt)
      fun s _ => ((P (standardDirection ds X v)).norm_coe_le_norm (x * γ s)).trans (hfirst X hX)
    change ‖P v (x * γ 1) - P v (x * γ 0)‖ ≤ W * Q * ‖X‖ at hm
    rw [hγ₁, hγ₀, mul_one] at hm
    calc
      _ ≤ W * Q * ‖X‖ := hm
      _ ≤ W * Q * (2 * ‖k.val - 1‖) := mul_le_mul_of_nonneg_left hXn (mul_nonneg hW hQ)
      _ = (2 * W) * Q * ‖k.val - 1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left (norm_nonneg _)) hQ hC) (norm_nonneg _)
  · have hscale : 2 ≤ 2 / r * ‖k.val - 1‖ := by
      calc
        2 = 2 / r * r := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hk) (by positivity)
    calc
      _ ≤ ‖P v (x * k)‖ + ‖P v x‖ := norm_sub_le _ _
      _ ≤ 2 * ‖P v‖ := by
        rw [two_mul]
        exact add_le_add ((P v).norm_coe_le_norm _) ((P v).norm_coe_le_norm _)
      _ ≤ (2 / r * ‖k.val - 1‖) * ‖P v‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
      _ = (2 / r) * ‖P v‖ * ‖k.val - 1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right hQ) (norm_nonneg _) hC) (norm_nonneg _)

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
