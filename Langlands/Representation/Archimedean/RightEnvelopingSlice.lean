import Langlands.Analysis.SmoothCartesianGerm
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace

/-! # Right enveloping differentiation on a translated abelian slice -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)
local notation "Test" => ManifoldTestFunction I G

open SmoothCartesianGerm

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] in
private theorem contDiff_test_comp (s : F → G)
    (hs : ContMDiff J I ∞ s) (f : Test) : ContDiff ℝ ∞ ((f : G → ℂ) ∘ s) :=
  contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- Take the germ of each right enveloping derivative restricted to the slice `s`. -/
def rightEnvelopingSliceEvaluation (s : F → G) (hs : ContMDiff J I ∞ s)
    (x : F) (f : Test) : U →ₗ[ℂ] SmoothCartesianGerm x where
  toFun u := ofFunction ((rightRegularTestEnvelopingAction u f : G → ℂ) ∘ s)
    (contDiff_test_comp s hs (rightRegularTestEnvelopingAction u f)).contDiffAt
  map_add' u v := by
    rw [map_add, LinearMap.add_apply]
    rfl
  map_smul' c u := by
    rw [map_smul, LinearMap.smul_apply]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem directional_translated_slice (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) (a : G) (f : Test) (y v : F) :
    fderiv ℝ (fun x => (f : G → ℂ) (a * χ x)) y v =
      groupDirectionalValue I (mfderiv J I χ 0 v) f (a * χ y) := by
  let q : G → ℂ := fun z => (f : G → ℂ) ((a * χ y) * z)
  let p : F → ℂ := fun z => (f : G → ℂ) (a * χ z)
  have hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q :=
    f.contMDiff.comp (contMDiff_const.mul contMDiff_id)
  have hp : ContDiff ℝ ∞ p :=
    contMDiff_iff_contDiff.mp (f.contMDiff.comp (contMDiff_const.mul hχ))
  have he : q ∘ χ = p ∘ (fun z : F => y + z) := by
    funext z
    simp only [q, p, comp_apply, hadd, mul_assoc]
  have hv : mvfderiv J (q ∘ χ) 0 v =
      mvfderiv I q 1 (mfderiv J I χ 0 v) :=
    mvfderiv_comp_apply_of_eq (0 : F) (hq.mdifferentiableAt (by simp))
      (hχ.mdifferentiableAt (by simp)) h₀ v
  rw [mvfderiv_eq_fderiv] at hv
  change fderiv ℝ (q ∘ χ) 0 v = _ at hv
  rw [he] at hv
  change fderiv ℝ (p ∘ (fun z : F => y + z)) 0 v = _ at hv
  have ht : HasFDerivAt (fun z : F => y + z) (ContinuousLinearMap.id ℝ F) 0 :=
    (hasFDerivAt_const_add_iff y).mpr (hasFDerivAt_id 0)
  have hd := (hp.differentiable (by simp) (y + 0)).hasFDerivAt.comp (0 : F) ht
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_zero] at hv
  exact hv

/-- The derivative at zero of a parametrization into the Lie group, in model coordinates. -/
def sliceTangent (χ : F → G) : F →L[ℝ] GroupLieAlgebra I G :=
  mfderiv J I χ 0

/-- On a left translate of a smooth additive parametrization, the complexified tangent
directions act on the restricted right enveloping evaluations by constant differentiation. -/
theorem rightEnvelopingSliceEvaluation_directional
    (χ : F → G) (hχ : ContMDiff J I ∞ χ)
    (h₀ : χ 0 = 1) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (a : G) (x : F) (f : Test) (u : U) (v : ℂ ⊗[ℝ] F) :
    let T := rightEnvelopingSliceEvaluation (fun y => a * χ y) (contMDiff_const.mul hχ) x f
    T (ι (((sliceTangent χ).toLinearMap.baseChange ℂ) v) * u) =
      complexDirectional x v (T u) := by
  dsimp only
  induction v using TensorProduct.inductionOn with
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, complexDirectional_tmul, Derivation.smul_apply]
    have he (X : GroupLieAlgebra I G) :
        ι (c ⊗ₜ[ℝ] X) = c • ι ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, smul_mul_assoc, map_smul]
    congr 1
    simp only [rightEnvelopingSliceEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
    rw [directional_ofFunction]
    apply ofFunction_eq_iff.mpr
    apply Eventually.of_forall
    intro y
    change (rightRegularTestEnvelopingAction (ι ((1 : ℂ) ⊗ₜ[ℝ] sliceTangent χ v) * u)
      f : G → ℂ) (a * χ y) =
      fderiv ℝ (fun t => (rightRegularTestEnvelopingAction u f : G → ℂ) (a * χ t)) y v
    rw [map_mul, Module.End.mul_apply, rightRegularTestEnvelopingAction_ι_tmul, one_smul]
    exact (directional_translated_slice χ hχ h₀ hadd a _ y v).symm
  | add v w hv hw =>
    simp only [map_add, add_mul, Derivation.add_apply, hv, hw]

end Langlands.Archimedean
