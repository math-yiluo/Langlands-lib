import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Representation.RealReductive.Induction

/-! # Compact translation spans of density operators -/

noncomputable section

open Function MeasureTheory Set

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "τ" => R.rightTranslateTest

/-- The left compact orbit span of an operator acting by right convolution. -/
def leftOperatorOrbitSpan (a : T) : Submodule ℂ T :=
  Submodule.span ℂ (range fun k : K => τ (k : G) * a)

/-- The right compact orbit span of an operator acting by right convolution. -/
def rightOperatorOrbitSpan (a : T) : Submodule ℂ T :=
  Submodule.span ℂ (range fun k : K => a * τ (k : G))

/-- The linear dependence of the convolution operator on a continuous density. -/
def compactDensityMap : C(K, ℂ) →ₗ[ℂ] T where
  toFun e := R.densityOperator (R.kExtend e)
  map_add' e e' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    rw [R.densityOperator_kExtend_apply (e + e').continuous, LinearMap.add_apply,
      Submodule.coe_add, Pi.add_apply, R.densityOperator_kExtend_apply e.continuous,
      R.densityOperator_kExtend_apply e'.continuous, ← integral_add
        (R.integrable_mul_test e.continuous f x) (R.integrable_mul_test e'.continuous f x)]
    simp only [ContinuousMap.add_apply, add_mul]
  map_smul' c e := by
    rw [RingHom.id_apply, ← R.densityOperator_smul c (R.continuous_kExtend e.continuous)]
    exact R.densityOperator_congr fun k => by simp

theorem rightTranslateTest_mul_densityOperator {h : G → ℂ} (hh : R.IsKFiniteDensity h) (k : K) :
    τ (k : G) * R.densityOperator h = R.compactDensityMap
      ⟨fun x => h ((k⁻¹ : K) * x), hh.1.comp (continuous_const.mul continuous_id)⟩ := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  change _ = (R.densityOperator (R.kExtend fun t => h ((k⁻¹ : K) * t)) f : G → ℂ) x
  rw [Module.End.mul_apply, rightTranslateTest_apply, R.densityOperator_apply hh.1,
    R.densityOperator_kExtend_apply
      (show Continuous (fun t : K => h ((k⁻¹ : K) * t)) from hh.1.comp (continuous_const.mul continuous_id))]
  rw [← integral_mul_left_eq_self (fun t : K => h ((k⁻¹ : K) * t) * (f : G → ℂ) (x * t)) k]
  simp [mul_assoc]

theorem densityOperator_mul_rightTranslateTest {h : G → ℂ} (hh : R.IsKFiniteDensity h) (k : K) :
    R.densityOperator h * τ (k : G) = R.compactDensityMap
      ⟨fun x => h (x * (k⁻¹ : K)), hh.1.comp (continuous_id.mul continuous_const)⟩ := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  change _ = (R.densityOperator (R.kExtend fun t => h (t * (k⁻¹ : K))) f : G → ℂ) x
  rw [Module.End.mul_apply, R.densityOperator_apply hh.1,
    R.densityOperator_kExtend_apply
      (show Continuous (fun t : K => h (t * (k⁻¹ : K))) from hh.1.comp (continuous_id.mul continuous_const))]
  rw [← integral_mul_right_eq_self (fun t : K => h (t * (k⁻¹ : K)) * (f : G → ℂ) (x * t)) k]
  simp [mul_assoc]

private theorem fg_span_compactDensityMap (e : K → C(K, ℂ))
    (he : (Submodule.span ℂ (range fun k => (e k : K → ℂ))).FG) :
    (Submodule.span ℂ (range fun k => R.compactDensityMap (e k))).FG := by
  have h : (Submodule.span ℂ (range e)).FG := by
    refine Submodule.fg_of_fg_map_injective (ContinuousMap.coeFnLinearMap ℂ)
      DFunLike.coe_injective ?_
    rw [Submodule.map_span, ← Set.range_comp]
    exact he
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def] using h.map R.compactDensityMap

theorem fg_leftOperatorOrbitSpan_densityOperator {h : G → ℂ} (hh : R.IsKFiniteDensity h) :
    (R.leftOperatorOrbitSpan (R.densityOperator h)).FG := by
  unfold leftOperatorOrbitSpan
  simp_rw [R.rightTranslateTest_mul_densityOperator hh]
  apply R.fg_span_compactDensityMap
  apply (Submodule.fg_iff_finiteDimensional _).mpr
  let W := Submodule.span ℂ (range fun k : K => fun x : K => h ((k : G) * x))
  let : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hh.2
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨k⁻¹, rfl⟩

theorem fg_rightOperatorOrbitSpan_densityOperator {h : G → ℂ} (hh : R.IsKFiniteDensity h) :
    (R.rightOperatorOrbitSpan (R.densityOperator h)).FG := by
  unfold rightOperatorOrbitSpan
  simp_rw [R.densityOperator_mul_rightTranslateTest hh]
  apply R.fg_span_compactDensityMap
  apply (Submodule.fg_iff_finiteDimensional _).mpr
  let W := Submodule.span ℂ (range fun k : K => fun x : K => h ((k : G) * x))
  let : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hh.2
  let v (k : K) : W := ⟨_, Submodule.subset_span ⟨k, rfl⟩⟩
  let L : Module.Dual ℂ W →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun ℓ x => ℓ (v x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(LinearMap.proj k⁻¹).comp W.subtype, rfl⟩

theorem isKFiniteDensity_rightTranslate {h : G → ℂ} (hh : R.IsKFiniteDensity h) (k : K) :
    R.IsKFiniteDensity (R.kExtend fun t => h (t * k)) := by
  have hc : Continuous (fun t : K => h (t * k)) := hh.1.comp (continuous_id.mul continuous_const)
  refine ⟨R.continuous_kExtend hc, ?_⟩
  let L := LinearMap.funLeft ℂ ℂ (fun x : K => x * k)
  have he (a : K) : (fun x : K => R.kExtend (fun t => h (t * k)) ((a : G) * x)) =
      L (fun x : K => h ((a : G) * x)) := by
    funext x
    change R.kExtend _ (a * x : K) = h ((a : G) * ↑(x * k))
    rw [kExtend_coe, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc]
  rw [funext he]
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def] using hh.2.map L

theorem enveloping_mul_densityOperator_mul_rightTranslateTest_mem
    (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
    {h : G → ℂ} (hh : R.IsKFiniteDensity h) (k : K) :
    R.envelopingTestAction u * R.densityOperator h * τ (k : G) ∈
      R.kFiniteDistributionAlgebra := by
  rw [mul_assoc, R.densityOperator_mul_rightTranslateTest hh]
  exact NonUnitalAlgebra.subset_adjoin ℂ ⟨SmoothKAutomorphism.refl, u, _,
    R.isKFiniteDensity_rightTranslate hh k⁻¹, rfl⟩

end Langlands.RealReductive.RealReductiveGroup
