import Langlands.HarmonicAnalysis.Distribution.ProductJetCovariance
import Langlands.HarmonicAnalysis.Distribution.RankOneRadialTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Elimination of a distribution supported on the rank-one wall -/

set_option autoImplicit false

noncomputable section

open TopologicalSpace
open scoped BigOperators ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)

/-- Every transverse derivative through order `n` vanishes on a test
with factor `q^(n+1)`. -/
theorem transverseProductJetCLM_normalCoordinatePowerTest_succ
    (n j : ℕ) (hj : j ≤ n) (g : Tests) :
    transverseProductJetCLM j (normalCoordinatePowerTest (n + 1) g) = 0 := by
  apply TestFunction.ext
  intro z
  apply ContinuousMultilinearMap.ext
  intro v
  rw [transverseProductJetCLM_apply_section, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [normalCoordinatePowerTest_apply]
  let φ : ℝ → ℝ := fun q => g (z, q)
  have hφ : ContDiff ℝ j φ := (g.contDiff.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  have hp : ContDiff ℝ j (fun q : ℝ => q ^ (n + 1)) := contDiff_id.pow _
  change (∏ k, v k) • iteratedDeriv j (fun q => φ q * q ^ (n + 1)) 0 = 0
  rw [iteratedDeriv_fun_mul hφ.contDiffAt hp.contDiffAt]
  have hz : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      iteratedDeriv i φ 0 * iteratedDeriv (j - i) (fun q : ℝ => q ^ (n + 1)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : j - i ≠ n + 1 := by omega
    simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hne, Nat.cast_zero, mul_zero]
  rw [hz, smul_zero]

private theorem productJetExtension_eq_normalCoordinatePowerTest
    (χ : 𝓓(V, ℝ)) (n : ℕ) (a : 𝓓(U, ℝ [×n]→L[ℝ] ℝ)) :
    ∃ g : Tests, productJetExtensionCLM χ n a = normalCoordinatePowerTest n g := by
  let ev := (ContinuousLinearMap.id ℝ (ℝ [×n]→L[ℝ] ℝ)).flipMultilinear
    (fun _ : Fin n => (1 : ℝ))
  let b := TestFunction.postcompCLM ((n.factorial : ℝ)⁻¹ • ev) a
  refine ⟨productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) b, ?_⟩
  ext ⟨z, q⟩
  have he : a z (fun _ : Fin n => q) = q ^ n * ev (a z) := by
    have h := (a z).map_smul_univ (fun _ : Fin n => q) (fun _ => (1 : ℝ))
    simpa [ev, smul_eq_mul] using h
  simp [productJetExtensionCLM_apply, normalCoordinatePowerTest_apply, b, he, smul_eq_mul]
  ring

/-- The weak radial equation with a source that depends only on the
restriction of a test to the wall. -/
def HasRankOneRadialBoundaryEquation (T : 𝓓'(W, ℂ)) (c : ℝ) (B : Tests →L[ℝ] Tests) : Prop :=
  ∀ g : Tests, (∀ z : Z, g (z, 0) = 0) → T (c • rankOneRadialTransposeTest g + B g) = 0

/-- A finite transverse jet distribution vanishes if its rank-one radial
equation has zero right-hand side on tests with zero restriction to the wall.
The other terms of the operator commute with multiplication by the normal
coordinate powers. -/
theorem eq_zero_of_rankOneRadialTransposeTest_on_wall
    (hV : (0 : ℝ) ∈ V) (T : 𝓓'(W, ℂ)) (n : ℕ) (hord : HasTransverseJetOrder T n)
    {c : ℝ} (hc : c ≠ 0) (B : Tests →L[ℝ] Tests)
    (hB : ∀ k (g : Tests), B (normalCoordinatePowerTest k g) = normalCoordinatePowerTest k (B g))
    (heq : HasRankOneRadialBoundaryEquation T c B) : T = 0 := by
  obtain ⟨χ, hχ⟩ := exists_test_eq_one_near_zero hV
  have hcoeff (i : ℕ) (hi : HasTransverseJetOrder T i) :
      transverseProductJetCoefficient T χ i = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    obtain ⟨g, hg⟩ := productJetExtension_eq_normalCoordinatePowerTest χ i a
    rw [transverseProductJetCoefficient_apply, hg]
    have hhigh (r : Tests) : T (normalCoordinatePowerTest (i + 1) r) = 0 :=
      hi _ fun j hj => transverseProductJetCLM_normalCoordinatePowerTest_succ i j hj r
    have h := heq (normalCoordinatePowerTest (i + 1) g) (fun z => by simp)
    rw [rankOneRadialTransposeTest_power_succ, hB] at h
    simp only [map_add, map_smul, hhigh, smul_zero, add_zero] at h
    have hpos : 0 < ((i : ℝ) + 1) * (4 * i + 2) := by positivity
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hc)).resolve_left hpos.ne'
  induction n with
  | zero =>
    exact distribution_eq_zero_of_coefficient_zero_at_order_zero T hord χ hχ (hcoeff 0 hord)
  | succ i ih =>
    exact ih (hasTransverseJetOrder_of_coefficient_eq_zero T i hord χ hχ (hcoeff (i + 1) hord))

end Langlands.HarmonicAnalysis
