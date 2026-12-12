import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Representation.RealReductive.SmoothTestL2

/-! # Invariant derivatives on the smooth test domain in `L²` -/

noncomputable section

open Filter Function Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- Invariant differentiation of a test function in the direction `Y`. -/
def invariantTestDerivative (Y : R.lieAlgebra) : Module.End ℂ R.smoothTestFunctions :=
  R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y))

theorem invariantTestDerivative_apply (Y : R.lieAlgebra) (f : R.smoothTestFunctions) (g : G) :
    (R.invariantTestDerivative Y f : G → ℂ) g =
      groupDirectionalValue I (R.expChartLieEquiv Y) f g := by
  rw [invariantTestDerivative, R.envelopingTestAction_ι_tmul_apply, one_smul]

theorem hasDerivAt_mul_exp_invariantTestDerivative (Y : R.lieAlgebra)
    (f : R.smoothTestFunctions) (g : G) :
    HasDerivAt (fun s : ℝ => (f : G → ℂ) (g * R.exp (s • Y)))
      ((R.invariantTestDerivative Y f : G → ℂ) g) 0 := by
  rw [R.invariantTestDerivative_apply]
  exact R.hasDerivAt_mul_exp_groupDirectionalValue f.2.1 Y g

theorem tsupport_invariantTestDerivative_subset (Y : R.lieAlgebra) (f : R.smoothTestFunctions) :
    tsupport (R.invariantTestDerivative Y f : G → ℂ) ⊆ tsupport (f : G → ℂ) := by
  simp_rw [funext (R.invariantTestDerivative_apply Y f)]
  exact Langlands.Geometry.Manifold.tsupport_groupDirectionalValue_subset (R.expChartLieEquiv Y) f

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

theorem inner_smoothTestToL2 (f g : R.smoothTestFunctions) :
    ⟪R.smoothTestToL2 μ f, R.smoothTestToL2 μ g⟫_ℂ =
      ∫ x, (g : G → ℂ) x * star ((f : G → ℂ) x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.smoothTestToL2_ae_eq μ f, R.smoothTestToL2_ae_eq μ g] with x hf hg
  rw [hf, hg, RCLike.inner_apply]
  rfl

theorem inner_invariantTestDerivative [BorelSpace G] [μ.IsMulRightInvariant]
    (Y : R.lieAlgebra) (f g : R.smoothTestFunctions) :
    ⟪R.smoothTestToL2 μ (R.invariantTestDerivative Y f), R.smoothTestToL2 μ g⟫_ℂ =
      -⟪R.smoothTestToL2 μ f, R.smoothTestToL2 μ (R.invariantTestDerivative Y g)⟫_ℂ := by
  let := R.t2Space
  let fStar : G → ℂ := fun x => star ((f : G → ℂ) x)
  have hfs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fStar :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contMDiff.comp f.2.1
  have hfsc : HasCompactSupport fStar := f.2.2.comp_left (star_zero ℂ)
  have hstar (x : G) :
      groupDirectionalValue I (R.expChartLieEquiv Y) fStar x =
        star ((R.invariantTestDerivative Y f : G → ℂ) x) := by
    rw [← (R.hasDerivAt_mul_exp_groupDirectionalValue hfs Y x).deriv]
    exact (R.hasDerivAt_mul_exp_invariantTestDerivative Y f x).star.deriv
  rw [R.inner_smoothTestToL2, R.inner_smoothTestToL2]
  have hip := integral_groupDirectionalValue_mul μ (R.expChartLieEquiv Y) g.2.1 hfs hfsc
  simp_rw [← R.invariantTestDerivative_apply Y g, hstar] at hip
  exact neg_eq_iff_eq_neg.mp hip.symm

variable [μ.IsOpenPosMeasure]

/-- Identifies smooth test functions with their image submodule in `L²`. -/
def smoothTestL2Equiv :
    R.smoothTestFunctions ≃ₗ[ℂ] LinearMap.range (R.smoothTestToL2 μ) :=
  LinearEquiv.ofInjective _ (R.smoothTestToL2_injective μ)

@[simp]
theorem coe_smoothTestL2Equiv (f : R.smoothTestFunctions) :
    (R.smoothTestL2Equiv μ f : Lp ℂ 2 μ) = R.smoothTestToL2 μ f :=
  rfl

/-- The invariant derivative as an endomorphism of the smooth test domain in `L²`. -/
def invariantTestL2Derivative (Y : R.lieAlgebra) :
    Module.End ℂ (LinearMap.range (R.smoothTestToL2 μ)) :=
  (R.smoothTestL2Equiv μ).conj (R.invariantTestDerivative Y)

@[simp]
theorem invariantTestL2Derivative_smoothTestL2Equiv (Y : R.lieAlgebra)
    (f : R.smoothTestFunctions) :
    R.invariantTestL2Derivative μ Y (R.smoothTestL2Equiv μ f) =
      R.smoothTestL2Equiv μ (R.invariantTestDerivative Y f) := by
  rw [invariantTestL2Derivative, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

theorem invariantTestL2Derivative_skew [BorelSpace G] [μ.IsMulRightInvariant]
    (Y : R.lieAlgebra) (x y : LinearMap.range (R.smoothTestToL2 μ)) :
    ⟪(R.invariantTestL2Derivative μ Y x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)⟫_ℂ =
      -⟪(x : Lp ℂ 2 μ), (R.invariantTestL2Derivative μ Y y : Lp ℂ 2 μ)⟫_ℂ := by
  obtain ⟨f, rfl⟩ := (R.smoothTestL2Equiv μ).surjective x
  obtain ⟨g, rfl⟩ := (R.smoothTestL2Equiv μ).surjective y
  simpa only [invariantTestL2Derivative_smoothTestL2Equiv, coe_smoothTestL2Equiv] using
    R.inner_invariantTestDerivative μ Y f g

end Langlands.RealReductive.RealReductiveGroup
