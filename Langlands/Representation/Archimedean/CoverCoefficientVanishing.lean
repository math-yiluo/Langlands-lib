import Langlands.Representation.Archimedean.CoverCoefficientAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Vanishing of scalar coefficients in lifted exponential coordinates -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Filter Function Langlands.Archimedean Langlands.LinearLieGroup
open scoped ContDiff TensorProduct Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} (hp : IsFiniteCentralCover p)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (C : E → V →ₗ[ℂ] ℂ) (g : E)
  (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hC : ∀ v, Continuous (fun x => C x v))
  (hD : ∀ x (v : V) (X : R.lieAlgebra),
    HasDerivAt (fun t : ℝ => C (x * R.coverExp p (t • X)) v)
      (C x (D (1 ⊗ₜ[ℝ] X) v)) 0)

local notation "F" => R.coverChartCoefficient p Y C g
local notation "dY" => fun i => D ((1 : ℂ) ⊗ₜ[ℝ] Y i)

set_option maxHeartbeats 650000 in
include hp hC hD in
/-- At a common zero of the coefficient family, all chart derivatives vanish. -/
theorem iteratedFDeriv_coverChartCoefficient_eq_zero (hg : C g = 0) (k : ℕ) (v : V) :
    iteratedFDeriv ℝ k (fun s => F s v) 0 = 0 := by
  have hcont (w : V) : ContDiff ℝ ∞ (fun s => F s w) :=
    R.contDiff_coverChartCoefficient Y C g hp D hC hD w
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    apply ContinuousMultilinearMap.ext
    intro m
    cases k with
    | zero =>
      simp [iteratedFDeriv_zero_apply, coverChartCoefficient, R.coverProductChart_zero p hp, hg]
    | succ k =>
      let a := m (Fin.last k)
      let ev := ContinuousLinearMap.apply ℝ ℂ a
      have hdiff : ContDiff ℝ k (fderiv ℝ (fun s => F s v)) :=
        (hcont v).fderiv_right (by simp)
      have hev := ev.iteratedFDeriv_comp_left (x := 0) hdiff.contDiffAt
        (le_rfl : (k : ℕ∞ω) ≤ k)
      rw [iteratedFDeriv_succ_apply_right]
      change (iteratedFDeriv ℝ k (fderiv ℝ (fun s => F s v)) 0 (Fin.init m)) a = _
      rw [show (iteratedFDeriv ℝ k (fderiv ℝ (fun s => F s v)) 0 (Fin.init m)) a =
          iteratedFDeriv ℝ k (ev ∘ fderiv ℝ (fun s => F s v)) 0 (Fin.init m) by
        rw [hev]
        rfl]
      let A (j i : Fin n) (s : Fin n → ℝ) :=
        (a j * R.chartCoeff Y s j i) • F s (dY i v)
      have hA (j i : Fin n) : ContDiff ℝ ∞ (fun s => a j * R.chartCoeff Y s j i) :=
        contDiff_const.mul (AnalyticOnNhd.contDiff fun s _ => R.analyticAt_chartCoeff Y j i s)
      have hAdiff (j i : Fin n) : ContDiff ℝ k (A j i) :=
        ((hA j i).smul (hcont _)).of_le (by simp)
      have hAz (j i : Fin n) : iteratedFDeriv ℝ k (A j i) 0 = 0 := by
        have hle := norm_iteratedFDeriv_smul_le (hA j i) (hcont (dY i v)) 0
          (n := k) (by simp : (k : ℕ∞ω) ≤ ∞)
        have hsum : (∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
            ‖iteratedFDeriv ℝ l (fun s => a j * R.chartCoeff Y s j i) 0‖ *
            ‖iteratedFDeriv ℝ (k - l) (fun s => F s (dY i v)) 0‖) = 0 := by
          apply Finset.sum_eq_zero
          intro l _
          rw [ih (k - l) (Nat.lt_succ_of_le (Nat.sub_le _ _))]
          simp
        exact norm_le_zero_iff.mp (by simpa only [hsum] using hle)
      have hder : ev ∘ fderiv ℝ (fun s => F s v) = fun s => ∑ j, ∑ i, A j i s := by
        funext s
        rw [comp_apply, (R.hasFDerivAt_coverChartCoefficient Y C g hp D hC hD v s).fderiv]
        simp only [ev, ContinuousLinearMap.apply_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.smul_sum,
          smul_smul, A]
      have hrow (j : Fin n) : iteratedFDeriv ℝ k (fun s => ∑ i, A j i s) 0 = 0 := by
        rw [iteratedFDeriv_fun_sum_apply fun i _ => (hAdiff j i).contDiffAt]
        simp only [hAz, Finset.sum_const_zero]
      have hall : iteratedFDeriv ℝ k (fun s => ∑ j, ∑ i, A j i s) 0 = 0 := by
        calc
          _ = ∑ j, iteratedFDeriv ℝ k (fun s => ∑ i, A j i s) 0 :=
            iteratedFDeriv_fun_sum_apply
              fun j _ => ContDiffAt.sum fun i _ => (hAdiff j i).contDiffAt
          _ = 0 := by simp only [hrow, Finset.sum_const_zero]
      simp only [hder, hall, zero_apply]

include hp hC hD in
/-- An analytic member of the coefficient family vanishes near a common zero. -/
theorem eventually_coverChartCoefficient_eq_zero (hg : C g = 0) (v : V)
    (hv : AnalyticAt ℝ (fun s => F s v) 0) :
    ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), F s v = 0 := by
  obtain ⟨q, r, hq⟩ := hv
  filter_upwards [Metric.eball_mem_nhds (0 : Fin n → ℝ) hq.r_pos] with s hs
  have hsum := hq.hasSum_iteratedFDeriv hs
  simp only [zero_add, R.iteratedFDeriv_coverChartCoefficient_eq_zero hp Y C g D hC hD hg,
    zero_apply, smul_zero] at hsum
  exact hsum.unique hasSum_zero

end Langlands.RealReductive.RealReductiveGroup
