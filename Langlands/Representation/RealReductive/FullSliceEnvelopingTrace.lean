import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-!
# Enveloping differentiation of full slice tests
-/

noncomputable section

open Filter Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
  UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- The enveloping algebra map induced by the complex exponential chart Lie map. -/
def chartEnvelopingHom :
    U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G) :=
  lift ℂ ((ι ℂ).comp R.complexChartLieHom)

/-- Regard a full slice test as a smooth compactly supported manifold test. -/
def fullSliceManifoldTest (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) : ManifoldTestFunction I G :=
  ⟨f.val, (R.mem_testFunction_of_fullSlice h₀ hs).mp f.property⟩

/-- Differentiate a full slice test by the enveloping action of left translations. -/
def fullSliceEnvelopingTest (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {χ : R.splitComponent →* ℂˣ} (z : U) (f : TestFunction R χ) : TestFunction R χ := by
  let q := leftRegularTestEnvelopingAction I (R.chartEnvelopingHom z)
    (R.fullSliceManifoldTest h₀ hs f)
  exact ⟨q.val, (R.mem_testFunction_of_fullSlice h₀ hs).mpr q.property⟩

variable (π : HilbertRepresentation.{v, w} G)

local notation "Hπ" => harishChandraSpace R π.toFrechet
local notation "Sπ" => Archimedean.smoothVectors I π.action

set_option backward.isDefEq.respectTransparency false in
private theorem lieDerivativeFrechet_eq_manifold (X : R.lieAlgebra) (x : Sπ) :
    lieDerivativeFrechet R π.toFrechet X x.val = lieDerivative I π.action X x.val := by
  let γ := fun t : ℝ => R.exp (t • X)
  let F : G → π.Space := orbitMap π.action x.val
  have h₀ : γ 0 = 1 := by simp [γ]
  have hγ := R.hasMFDerivAt_of_hasDerivAt_toUnits h₀ (R.hasDerivAt_toUnits_exp_smul X)
  have hF : MDifferentiableAt I 𝓘(ℝ, π.Space) F (γ 0) :=
    x.property.mdifferentiableAt (by simp)
  let D : G → R.lieAlgebra →L[ℝ] π.Space := fun g => mfderiv I 𝓘(ℝ, π.Space) F g
  have hx : HasFDerivAt (F ∘ γ) ((D (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 :=
    (hF.hasMFDerivAt.comp 0 hγ).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => π.action (γ t) x.val)
      (lieDerivative I π.action X x.val) 0 := by
    change HasDerivAt (F ∘ γ) (D 1 X) 0
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, h₀] using HasFDerivAt.hasDerivAt hx
  apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  change Tendsto (fun t : ℝ => t⁻¹ • (π.action (γ t) x.val - x.val)) (𝓝[≠] 0) _
  simpa only [γ, zero_add, zero_smul, exp_zero, map_one,
    one_apply_eq_self] using h

set_option backward.isDefEq.respectTransparency false in
private theorem envelopingAction_harishChandra_eq_manifold (z : U) (x : Hπ) (y : Sπ)
    (hxy : x.val = y.val) :
    (lift ℂ (harishChandraLieAction R π.toFrechet) z x).val =
      (SmoothVectorManifold.envelopingAction I π.action (R.chartEnvelopingHom z) y).val := by
  let A := lift ℂ (harishChandraLieAction R π.toFrechet)
  let B := (SmoothVectorManifold.envelopingAction I π.action).comp R.chartEnvelopingHom
  change (A z x).val = (B z y).val
  induction z using InfinitesimalCharacter.envInduction generalizing x y with
  | algebraMap c =>
    rw [A.commutes, B.commutes]
    exact congrArg (c • ·) hxy
  | «ι» Z =>
    change (A (ι ℂ Z) x).val =
      (SmoothVectorManifold.envelopingAction I π.action (R.chartEnvelopingHom (ι ℂ Z)) y).val
    rw [show A (ι ℂ Z) = harishChandraLieAction R π.toFrechet Z from lift_ι_apply _ _ _,
      chartEnvelopingHom, lift_ι_apply, LieHom.comp_apply]
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      have hChart : R.complexChartLieHom (c ⊗ₜ[ℝ] X) = c ⊗ₜ[ℝ] (show GroupLieAlgebra I G from X) :=
        rfl
      rw [harishChandraLieAction_tmul, hChart, SmoothVectorManifold.envelopingAction_ι_tmul]
      change c • lieDerivativeFrechet R π.toFrechet X x.val = _
      rw [hxy, R.lieDerivativeFrechet_eq_manifold π X y]
    | add Z W hZ hW =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hZ, hW]
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hz x y hxy, hw x y hxy]
  | mul z w hz hw =>
    simp only [map_mul, Module.End.mul_apply]
    exact hz (A w x) (B w y) (hw x y hxy)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the enveloping derivative of a full slice test applies the corresponding
Harish-Chandra operator to any integrated vector in the Harish-Chandra space. -/
theorem integratedOperator_envelopingTest_apply_of_fullSlice
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {χ : R.splitComponent →* ℂˣ} (z : U) (f : TestFunction R χ)
    (x : π.Space) (y : Hπ) (hy : integratedOperator π μ f x = y.val) :
    integratedOperator π μ (R.fullSliceEnvelopingTest h₀ hs z f) x =
      (lift ℂ (harishChandraLieAction R π.toFrechet) z y).val := by
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let F := R.fullSliceManifoldTest h₀ hs f
  let Q := leftRegularTestEnvelopingAction I (R.chartEnvelopingHom z) F
  let B := smoothIntegratedManifoldTestAction I π.action π.continuous_action m
  have hmap (p : ManifoldTestFunction I G) :
      (B p x).val = ∫ g : R.zeroGroup, p.val (g : G) • π.action (g : G) x ∂μ := by
    change (smoothIntegratedManifoldTestAction I π.action π.continuous_action m p x).val = _
    rw [coe_smoothIntegratedManifoldTestAction_apply, integratedManifoldTestAction_apply]
    exact e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun g : G => p.val g • π.action g x)
  have hF : y.val = (B F x).val := by
    rw [hmap]
    exact hy.symm
  calc
    _ = (B Q x).val := (hmap Q).symm
    _ = (SmoothVectorManifold.envelopingAction I π.action (R.chartEnvelopingHom z)
        (B F x)).val := congrArg Subtype.val
          (smoothIntegratedManifoldTestAction_enveloping_apply I π.action π.continuous_action m
            (R.chartEnvelopingHom z) F x)
    _ = _ := (R.envelopingAction_harishChandra_eq_manifold π z y (B F x) hF).symm

end Langlands.RealReductive.RealReductiveGroup
