import Langlands.Analysis.RankOneRadialBoundary
import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianTest
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The transverse quadratic operator on rank-one radial tests -/

set_option autoImplicit false

noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U : Opens (Z × ℝ)}

private theorem deriv_normalSection {f : Z × ℝ → ℝ} (hf : Differentiable ℝ f)
    (z : Z) (q : ℝ) :
    deriv (fun s : ℝ => f (z, s)) q = fderiv ℝ f (z, q) (0, 1) := by
  have h : HasDerivAt (fun s : ℝ => (z, s)) (0, 1) q :=
    (hasDerivAt_const q z).prodMk (hasDerivAt_id q)
  exact ((hf (z, q)).hasFDerivAt.comp_hasDerivAt q h).deriv

theorem lineDerivCLM_apply_normalSection (g : 𝓓(U, ℝ)) (z : Z) (q : ℝ) :
    (TestFunction.lineDerivCLM ℝ (0, 1) g : 𝓓(U, ℝ)) (z, q) =
      deriv (fun s : ℝ => g (z, s)) q := by
  rw [lineDerivCLM_smoothTest_apply, deriv_normalSection (g.contDiff.differentiable (by simp))]

variable [FiniteDimensional ℝ Z]

local notation "dQ" => TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) ((0 : Z), (1 : ℝ))

/-- Multiply a test by the indicated power of the normal quadratic coordinate. -/
def normalCoordinatePowerTest (n : ℕ) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  localScalarMultiplierCLM ((contDiff_snd (𝕜 := ℝ) (E := Z) (F := ℝ) (n := ∞)).pow n).contDiffOn

@[simp]
theorem normalCoordinatePowerTest_apply (n : ℕ) (g : 𝓓(U, ℝ)) (p : Z × ℝ) :
    normalCoordinatePowerTest n g p = g p * p.2 ^ n :=
  localScalarMultiplierCLM_apply _ _ _

/-- The transpose `4q ∂² + 2 ∂` on real tests in the quadratic coordinate. -/
def rankOneRadialTransposeTest : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  ((4 : ℝ) • (normalCoordinatePowerTest 1).comp ((dQ).comp dQ)) + (2 : ℝ) • dQ

theorem rankOneRadialTransposeTest_apply (g : 𝓓(U, ℝ)) (z : Z) (q : ℝ) :
    rankOneRadialTransposeTest g (z, q) =
      4 * q * deriv (deriv (fun s : ℝ => g (z, s))) q + 2 * deriv (fun s : ℝ => g (z, s)) q := by
  simp only [rankOneRadialTransposeTest, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    normalCoordinatePowerTest_apply, pow_one, lineDerivCLM_apply_normalSection, smul_eq_mul]
  ring

theorem ofReal_rankOneRadialTransposeTest_apply (g : 𝓓(U, ℝ)) (z : Z) (q : ℝ) :
    (rankOneRadialTransposeTest g (z, q) : ℂ) =
      Langlands.Analysis.rankOneRadialTranspose (fun s : ℝ => (g (z, s) : ℂ)) q := by
  let φ : ℝ → ℝ := fun s => g (z, s)
  have hφ : ContDiff ℝ 2 φ := (g.contDiff.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  have h₁ : deriv (fun s => (φ s : ℂ)) = fun s => ((deriv φ s : ℝ) : ℂ) := by
    funext s
    exact ((hφ.differentiable (by norm_num) s).hasDerivAt.ofReal_comp).deriv
  have h₂ : deriv (fun s => ((deriv φ s : ℝ) : ℂ)) q = ((deriv (deriv φ) q : ℝ) : ℂ) :=
    ((hφ.differentiable_deriv_two q).hasDerivAt.ofReal_comp).deriv
  rw [rankOneRadialTransposeTest_apply]
  change ((4 * q * deriv (deriv φ) q + 2 * deriv φ q : ℝ) : ℂ) =
    4 * (q : ℂ) * deriv (deriv (fun s => (φ s : ℂ))) q + 2 * deriv (fun s => (φ s : ℂ)) q
  rw [h₁, h₂]
  push_cast
  rfl

private theorem rankOneRadialTranspose_real_pow_succ_mul {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (n : ℕ) (q : ℝ) :
    let M (g : ℝ → ℝ) (t : ℝ) := 4 * t * deriv (deriv g) t + 2 * deriv g t
    M (fun t => φ t * t ^ (n + 1)) q =
      ((n : ℝ) + 1) * (4 * n + 2) * q ^ n * φ q +
        q ^ (n + 1) * (M φ q + 8 * ((n : ℝ) + 1) * deriv φ q) := by
  intro M
  have hφd := hφ.differentiable (by norm_num)
  have hφdd := hφ.differentiable_deriv_two
  have hp (t : ℝ) : HasDerivAt (fun r : ℝ => r ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t := by
    simpa using hasDerivAt_pow (n + 1) t
  have hp₀ : HasDerivAt (fun r : ℝ => r ^ n) ((n : ℝ) * q ^ (n - 1)) q := by
    exact hasDerivAt_pow n q
  have h1 : deriv (fun t => φ t * t ^ (n + 1)) =
      fun t => deriv φ t * t ^ (n + 1) + φ t * (((n : ℝ) + 1) * t ^ n) := by
    funext t
    exact ((hφd t).hasDerivAt.mul (hp t)).deriv
  have h2 := (((hφdd q).hasDerivAt.mul (hp q)).add
    ((hφd q).hasDerivAt.mul (hp₀.const_mul ((n : ℝ) + 1)))).deriv
  change deriv (fun t => deriv φ t * t ^ (n + 1) +
    φ t * (((n : ℝ) + 1) * t ^ n)) q = _ at h2
  have hq : q * ((n : ℝ) * q ^ (n - 1)) = (n : ℝ) * q ^ n := by
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]; ring
  dsimp [M]
  rw [h1, h2]
  simp only [pow_succ]
  linear_combination 4 * ((n : ℝ) + 1) * φ q * hq

/-- Applying the radial transpose to a test with a factor `q^(n+1)` has
leading factor `q^n`, with nonzero coefficient at each nonnegative order. -/
theorem rankOneRadialTransposeTest_power_succ (n : ℕ) (g : 𝓓(U, ℝ)) :
    rankOneRadialTransposeTest (normalCoordinatePowerTest (n + 1) g) =
      (((n : ℝ) + 1) * (4 * n + 2)) • normalCoordinatePowerTest n g +
        normalCoordinatePowerTest (n + 1)
          (rankOneRadialTransposeTest g + (8 * ((n : ℝ) + 1)) • dQ g) := by
  ext ⟨z, q⟩
  have hφ : ContDiff ℝ 2 (fun t : ℝ => g (z, t)) :=
    (g.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have h := rankOneRadialTranspose_real_pow_succ_mul hφ n q
  simp only [rankOneRadialTransposeTest_apply, normalCoordinatePowerTest_apply, add_apply,
    smul_apply, lineDerivCLM_apply_normalSection, smul_eq_mul]
  convert h using 1
  ring

end Langlands.HarmonicAnalysis
