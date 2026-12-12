import Langlands.Representation.RealReductive.InvariantTestL2

/-! # Smooth pullbacks on the test domain in `L²` -/

noncomputable section

open Function Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff ENNReal Manifold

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

/-- Pullback by a smooth homeomorphism with smooth inverse on the test functions. -/
def smoothTestPullback (e : G ≃ₜ G) (he : ContMDiff I I ∞ e)
    (he' : ContMDiff I I ∞ e.symm) : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions where
  toFun f := ⟨(f : G → ℂ) ∘ e, R.comp_mem_smoothTestFunctions f.2 e he⟩
  invFun f := ⟨(f : G → ℂ) ∘ e.symm, R.comp_mem_smoothTestFunctions f.2 e.symm he'⟩
  left_inv f := Subtype.ext (funext fun x => congrArg (f : G → ℂ) (e.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg (f : G → ℂ) (e.symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem smoothTestPullback_apply (e : G ≃ₜ G) (he : ContMDiff I I ∞ e)
    (he' : ContMDiff I I ∞ e.symm) (f : R.smoothTestFunctions) (g : G) :
    (R.smoothTestPullback e he he' f : G → ℂ) g = (f : G → ℂ) (e g) :=
  rfl

/-- The left regular action on smooth test functions. -/
def leftTranslateSmoothTest (g : G) : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions :=
  R.smoothTestPullback (Homeomorph.mulLeft g⁻¹) contMDiff_mul_left contMDiff_mul_left

@[simp]
theorem leftTranslateSmoothTest_apply (g : G) (f : R.smoothTestFunctions) (x : G) :
    (R.leftTranslateSmoothTest g f : G → ℂ) x = (f : G → ℂ) (g⁻¹ * x) :=
  rfl

theorem invariantTestDerivative_leftTranslateSmoothTest (X : R.lieAlgebra) (g : G)
    (f : R.smoothTestFunctions) :
    R.invariantTestDerivative X (R.leftTranslateSmoothTest g f) =
      R.leftTranslateSmoothTest g (R.invariantTestDerivative X f) := by
  apply Subtype.ext
  funext x
  rw [R.invariantTestDerivative_apply, R.leftTranslateSmoothTest_apply,
    R.invariantTestDerivative_apply]
  exact groupDirectionalValue_leftTranslation I (R.expChartLieEquiv X) g⁻¹ f x

/-- Right translation as a linear equivalence of the smooth test functions. -/
def rightTranslateSmoothTestEquiv (g : G) : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions :=
  R.smoothTestPullback (Homeomorph.mulRight g) contMDiff_mul_right contMDiff_mul_right

@[simp]
theorem rightTranslateSmoothTestEquiv_apply (g : G) (f : R.smoothTestFunctions) :
    R.rightTranslateSmoothTestEquiv g f = R.rightTranslateTest g f :=
  rfl

section Measure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
private theorem compMeasurePreserving_symm_apply (e : G ≃ₜ G) (he : MeasurePreserving e μ μ)
    (he' : MeasurePreserving e.symm μ μ) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving e.symm he' (Lp.compMeasurePreserving e he v) = v := by
  rw [← Lp.compMeasurePreserving_comp_apply _ he he']
  have hid : (e : G → G) ∘ e.symm = id := funext e.apply_symm_apply
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (he.comp he')).trans
    (Filter.EventuallyEq.of_eq (by rw [hid, comp_id]))

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pullback on `L²` by a measure-preserving homeomorphism with measure-preserving inverse. -/
def l2Pullback (e : G ≃ₜ G) (he : MeasurePreserving e μ μ)
    (he' : MeasurePreserving e.symm μ μ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearEquiv :=
    { Lp.compMeasurePreservingₗ ℂ e he with
      invFun := Lp.compMeasurePreserving e.symm he'
      left_inv := compMeasurePreserving_symm_apply μ e he he'
      right_inv := compMeasurePreserving_symm_apply μ e.symm he' he }
  norm_map' v := Lp.norm_compMeasurePreserving v he

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
theorem l2Pullback_ae_eq (e : G ≃ₜ G) (he : MeasurePreserving e μ μ)
    (he' : MeasurePreserving e.symm μ μ) (v : Lp ℂ 2 μ) :
    l2Pullback μ e he he' v =ᵐ[μ] (v : G → ℂ) ∘ e :=
  Lp.coeFn_compMeasurePreserving v he

theorem smoothTestToL2_smoothTestPullback [IsFiniteMeasureOnCompacts μ] (e : G ≃ₜ G)
    (hd : ContMDiff I I ∞ e) (hd' : ContMDiff I I ∞ e.symm)
    (he : MeasurePreserving e μ μ) (he' : MeasurePreserving e.symm μ μ) (f : R.smoothTestFunctions) :
    R.smoothTestToL2 μ (R.smoothTestPullback e hd hd' f) =
      l2Pullback μ e he he' (R.smoothTestToL2 μ f) := by
  exact (Lp.toLp_compMeasurePreserving (R.memLp_smoothTest μ f) he).symm

/-- The left regular action on `L²` for a left-invariant measure. -/
def leftTranslateL2 [μ.IsMulLeftInvariant] (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  l2Pullback μ (Homeomorph.mulLeft g⁻¹) (measurePreserving_mul_left μ g⁻¹)
    (measurePreserving_mul_left μ g⁻¹⁻¹)

theorem smoothTestToL2_leftTranslateSmoothTest [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (g : G) (f : R.smoothTestFunctions) :
    R.smoothTestToL2 μ (R.leftTranslateSmoothTest g f) =
      leftTranslateL2 μ g (R.smoothTestToL2 μ f) :=
  R.smoothTestToL2_smoothTestPullback μ _ _ _ _ _ _

/-- The right regular action on `L²` for a right-invariant measure. -/
def rightTranslateL2 [μ.IsMulRightInvariant] (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  l2Pullback μ (Homeomorph.mulRight g) (measurePreserving_mul_right μ g)
    (measurePreserving_mul_right μ g⁻¹)

theorem smoothTestToL2_rightTranslateSmoothTestEquiv [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulRightInvariant] (g : G) (f : R.smoothTestFunctions) :
    R.smoothTestToL2 μ (R.rightTranslateSmoothTestEquiv g f) =
      rightTranslateL2 μ g (R.smoothTestToL2 μ f) :=
  R.smoothTestToL2_smoothTestPullback μ _ _ _ _ _ _

end Measure

end Langlands.RealReductive.RealReductiveGroup
