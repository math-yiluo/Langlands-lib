import Langlands.Algebra.ComplexLieExtension
import Langlands.Geometry.Manifold.SmoothGroupLieDifferential
import Langlands.Geometry.Manifold.VectorFieldCommutator
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # The right enveloping action on smooth scalar functions -/

noncomputable section

open Langlands.Geometry.Manifold UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance smoothScalarNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance smoothScalarNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance smoothScalarExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance smoothScalarLieGroup : LieGroup (𝓘(ℝ, R.lieAlgebra)) ∞ G := R.lieGroup ∞

local notation "IM" => 𝓘(ℝ, R.lieAlgebra)
local notation "J" => 𝓘(ℝ, ℂ)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

/-- Smooth complex-valued functions in the exponential charts. -/
def smoothScalarFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | ContMDiff IM J ∞ f}
  zero_mem' := contMDiff_const
  add_mem' := ContMDiff.add
  smul_mem' c _ hf := ((ContinuousLinearMap.mul ℝ ℂ c).contMDiff).comp hf

local notation "S" => R.smoothScalarFunctions

/-- Differentiation along `g ↦ g exp(tX)` as an endomorphism of smooth functions. -/
def smoothScalarRightDerivative (X : R.lieAlgebra) : Module.End ℂ S where
  toFun f := ⟨groupDirectionalValue IM (R.expChartLieEquiv X) f,
    contMDiff_groupDirectionalValue IM (R.expChartLieEquiv X) f.2⟩
  map_add' f q := Subtype.ext (funext fun g =>
    groupDirectionalValue_add IM (R.expChartLieEquiv X) f.2 q.2 g)
  map_smul' c f := Subtype.ext (funext fun g =>
    groupDirectionalValue_const_smul IM (R.expChartLieEquiv X) c f.2 g)

theorem hasDerivAt_smoothScalarRightDerivative (X : R.lieAlgebra) (f : S) (g : G) :
    HasDerivAt (fun t : ℝ => (f : G → ℂ) (g * R.exp (t • X)))
      ((R.smoothScalarRightDerivative X f : G → ℂ) g) 0 := by
  let F : R.lieAlgebra → ℂ := fun Y => (f : G → ℂ) (g * R.exp Y)
  have hs : ContMDiff IM J ∞ (f : G → ℂ) := f.2
  have hF : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((R.contMDiffAt_iff_contDiffAt_mul_exp.mp (hs g)).differentiableAt (by simp)).hasFDerivAt
  have hm : HasMFDerivAt IM J (fun y : G => (f : G → ℂ) (g * y)) 1 (fderiv ℝ F 0) := by
    refine ⟨(hs.continuous.comp (continuous_const.mul continuous_id)).continuousAt, ?_⟩
    have heq : writtenInExtChartAt IM J (1 : G) (fun y : G => (f : G → ℂ) (g * y)) = F := by
      funext Y
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id, R.extChartAt_symm_apply, one_mul, F]
    rw [heq, R.extChartAt_self, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ]
    exact hF
  have hcurve : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    have heq : (⇑((ContinuousLinearMap.id ℝ ℝ).smulRight X) : ℝ → R.lieAlgebra) =
        fun t => t • X := by
      funext t
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [← heq]
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight X).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  have hF' : HasFDerivAt F (fderiv ℝ F 0) ((fun t : ℝ => t • X) 0) := by
    simpa only [zero_smul] using hF
  change HasDerivAt _ (groupDirectionalValue IM (R.expChartLieEquiv X) f g) 0
  unfold groupDirectionalValue mvfderiv
  rw [hm.mfderiv]
  exact hF'.comp_hasDerivAt 0 hcurve

private def smoothScalarRealRightLieAction : R.lieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ S where
  toFun := R.smoothScalarRightDerivative
  map_add' X Y := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    change groupDirectionalValue IM (R.expChartLieEquiv (X + Y)) f g = _
    rw [map_add, groupDirectionalValue_add_direction]
    rfl)
  map_smul' c X := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    change groupDirectionalValue IM (R.expChartLieEquiv (c • X)) f g = _
    rw [map_smul, groupDirectionalValue_smul_direction]
    rfl)
  map_lie' := by
    intro X Y
    let : CompleteSpace R.lieAlgebra := FiniteDimensional.complete ℝ R.lieAlgebra
    let : LieGroup IM (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    rw [LieRing.of_associative_ring_bracket]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change groupDirectionalValue IM (R.expChartLieEquiv ⁅X, Y⁆) f g =
      groupDirectionalValue IM (R.expChartLieEquiv X)
        (R.smoothScalarRightDerivative Y f) g -
      groupDirectionalValue IM (R.expChartLieEquiv Y)
        (R.smoothScalarRightDerivative X f) g
    rw [R.expChartLieEquiv.map_lie]
    exact groupDirectionalValue_commutator_of_vectorFieldCommutator IM
      (smoothVectorFieldCommutator_proof (I := IM) (M := G))
      (R.expChartLieEquiv X) (R.expChartLieEquiv Y) f.2 g

/-- The complexified Lie algebra acts by the complex-linear extension of the real
right derivatives. -/
def smoothScalarRightLieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ S :=
  Langlands.Algebra.ComplexLieExtension.lie R.smoothScalarRealRightLieAction

/-- The action of the enveloping algebra by right differentiation of smooth functions. -/
def smoothScalarRightEnveloping : U →ₐ[ℂ] Module.End ℂ S :=
  lift ℂ R.smoothScalarRightLieAction

@[simp] theorem smoothScalarRightLieAction_real (X : R.lieAlgebra) :
    R.smoothScalarRightLieAction ((1 : ℂ) ⊗ₜ[ℝ] X) = R.smoothScalarRightDerivative X := by
  rw [smoothScalarRightLieAction, Langlands.Algebra.ComplexLieExtension.lie_tmul, one_smul]
  rfl

@[simp] theorem smoothScalarRightEnveloping_real (X : R.lieAlgebra) :
    R.smoothScalarRightEnveloping (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) = R.smoothScalarRightDerivative X := by
  rw [smoothScalarRightEnveloping, lift_ι_apply, R.smoothScalarRightLieAction_real]

private theorem smoothScalarRightEnveloping_intertwine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (B : V →ₗ[ℂ] S)
    (hB : ∀ (X : R.lieAlgebra) (w : V),
      B (d ((1 : ℂ) ⊗ₜ[ℝ] X) w) = R.smoothScalarRightDerivative X (B w))
    (u : U) (w : V) :
    B (lift ℂ d u w) = R.smoothScalarRightEnveloping u (B w) := by
  refine Langlands.Archimedean.envelopingAction_intertwine d R.smoothScalarRightLieAction B
    (fun Y w => ?_) u w
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
    have h : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hB,
      R.smoothScalarRightLieAction_real]
  | add Y Z hY hZ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hY, hZ]

/-- A subspace of smooth functions with a compatible differential action inherits the
enveloping action by inclusion. -/
theorem smoothScalarRightEnveloping_inclusion {V : Submodule ℂ (G → ℂ)} (hV : V ≤ S)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ (X : R.lieAlgebra) (w : V) (g : G),
      (d ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
        deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0)
    (u : U) (w : V) :
    Submodule.inclusion hV (lift ℂ d u w) =
      R.smoothScalarRightEnveloping u (Submodule.inclusion hV w) := by
  refine R.smoothScalarRightEnveloping_intertwine d (Submodule.inclusion hV) (fun X x => ?_) u w
  apply Subtype.ext
  funext g
  change (d ((1 : ℂ) ⊗ₜ[ℝ] X) x : G → ℂ) g =
    (R.smoothScalarRightDerivative X (Submodule.inclusion hV x) : G → ℂ) g
  exact (hd X x g).trans (R.hasDerivAt_smoothScalarRightDerivative X
    (Submodule.inclusion hV x) g).deriv

/-- Left pullback by multiplication by a fixed group element. -/
def smoothScalarLeftTranslate (a : G) : Module.End ℂ S where
  toFun f := ⟨fun g => (f : G → ℂ) (a * g), ContMDiff.comp f.2 (contMDiff_const.mul contMDiff_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem smoothScalarLeftTranslate_apply (a : G) (f : S) (g : G) :
    (R.smoothScalarLeftTranslate a f : G → ℂ) g = (f : G → ℂ) (a * g) := rfl

theorem smoothScalarLeftTranslate_rightEnveloping (a : G) (u : U) (f : S) :
    R.smoothScalarLeftTranslate a (R.smoothScalarRightEnveloping u f) =
      R.smoothScalarRightEnveloping u (R.smoothScalarLeftTranslate a f) := by
  refine R.smoothScalarRightEnveloping_intertwine R.smoothScalarRightLieAction
    (R.smoothScalarLeftTranslate a) (fun X w => ?_) u f
  apply Subtype.ext
  funext g
  rw [R.smoothScalarRightLieAction_real, R.smoothScalarLeftTranslate_apply]
  rw [← (R.hasDerivAt_smoothScalarRightDerivative X w (a * g)).deriv,
    ← (R.hasDerivAt_smoothScalarRightDerivative X (R.smoothScalarLeftTranslate a w) g).deriv]
  simp only [R.smoothScalarLeftTranslate_apply, mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
