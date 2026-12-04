import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Complex.Basic

/-! # Holomorphic descent along a surjective operator -/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem analyticAt_comp_operator {f : X → F →L[ℂ] G} {g : X → E →L[ℂ] F} {x : X}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => (f z).comp (g z)) x :=
  ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear (f x, g x)).comp
    (f := fun z => (f z, g z)) (hf.prod hg)

/-- The local right-inverse family `z ↦ S ∘ (B z ∘ S)⁻¹` attached to a right
inverse `S` of `B x`. Here `Ring.inverse` is the inverse where `B z ∘ S` is a
unit and zero elsewhere. -/
def localRightInverse (B : X → E →L[ℂ] F) (S : F →L[ℂ] E) (z : X) : F →L[ℂ] E :=
  S.comp (Ring.inverse ((B z).comp S))

variable [CompleteSpace F]

/-- A holomorphic family of operators with a continuous right inverse at the
base point has a holomorphic local family of right inverses. -/
theorem exists_analyticAt_rightInverse
    {B : X → E →L[ℂ] F} {x : X} (hB : AnalyticAt ℂ B x) (S : F →L[ℂ] E)
    (hS : (B x).comp S = ContinuousLinearMap.id ℂ F) :
    ∃ R : X → F →L[ℂ] E, AnalyticAt ℂ R x ∧
      ∀ᶠ z in 𝓝 x, (B z).comp (R z) = ContinuousLinearMap.id ℂ F := by
  let T (z : X) : F →L[ℂ] F := (B z).comp S
  have hT : AnalyticAt ℂ T x := analyticAt_comp_operator hB analyticAt_const
  have hTx : T x = 1 := hS
  have hUnit : IsUnit (T x) := hTx ▸ isUnit_one
  have hi : AnalyticAt ℂ (fun z => Ring.inverse (T z)) x :=
    ((analyticOnNhd_inverse (𝕜 := ℂ)) (T x) hUnit).comp hT
  let R (z : X) : F →L[ℂ] E := localRightInverse B S z
  refine ⟨R, analyticAt_comp_operator analyticAt_const hi, ?_⟩
  filter_upwards [hT.continuousAt.eventually (Units.isOpen.mem_nhds hUnit)] with z hz
  obtain ⟨u, hu⟩ := hz
  calc
    (B z).comp (R z) = T z * Ring.inverse (T z) := rfl
    _ = 1 := by rw [← hu, Ring.inverse_unit, Units.mul_inv]

/-- The finite-dimensional target case requires only surjectivity at the
base point, since a linear right inverse on the target is continuous. -/
theorem exists_analyticAt_rightInverse_of_surjective [FiniteDimensional ℂ F]
    {B : X → E →L[ℂ] F} {x : X} (hB : AnalyticAt ℂ B x) (hsurj : Function.Surjective (B x)) :
    ∃ R : X → F →L[ℂ] E, AnalyticAt ℂ R x ∧
      ∀ᶠ z in 𝓝 x, (B z).comp (R z) = ContinuousLinearMap.id ℂ F := by
  obtain ⟨S, hS⟩ := (B x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  let R : F →L[ℂ] E := ⟨S, S.continuous_of_finiteDimensional⟩
  refine exists_analyticAt_rightInverse hB R ?_
  ext y
  exact LinearMap.congr_fun hS y

/-- A factor through a locally surjective holomorphic family extends
holomorphically when the composite does. -/
theorem exists_analyticAt_descendedOperator [FiniteDimensional ℂ F]
    {A : X → E →L[ℂ] G} {B : X → E →L[ℂ] F} {M : X → F →L[ℂ] G} {x : X}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) (hsurj : Function.Surjective (B x))
    (hAB : ∀ᶠ z in 𝓝[≠] x, A z = (M z).comp (B z)) :
    ∃ M₀ : X → F →L[ℂ] G, AnalyticAt ℂ M₀ x ∧ M₀ =ᶠ[𝓝[≠] x] M := by
  obtain ⟨R, hR, hId⟩ := exists_analyticAt_rightInverse_of_surjective hB hsurj
  refine ⟨fun z => (A z).comp (R z), analyticAt_comp_operator hA hR, ?_⟩
  filter_upwards [hAB, hId.filter_mono nhdsWithin_le_nhds] with z hcomp hz
  rw [hcomp, ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.comp_id]

end Langlands.Analysis
