import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Smooth tests on the identity component -/

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

@[simp] theorem identityComponent_exp_coe (X : R.identityComponent.lieAlgebra) :
    (R.identityComponent.exp X : G) = R.exp (R.identityComponentLieEquiv X) :=
  R.coe_identityComponent_exp X

variable {E : Type*}

section Extension

variable [Zero E]

/-- Extension by zero of a function defined on the identity component. -/
def extendIdentityComponentByZero (f : H → E) (g : G) : E := by
  classical
  exact if hg : g ∈ H then f ⟨g, hg⟩ else 0

@[simp] theorem extendIdentityComponentByZero_coe (f : H → E) (g : H) :
    extendIdentityComponentByZero f (g : G) = f g := by
  simp only [extendIdentityComponentByZero, dite_eq_left g.property]

theorem extendIdentityComponentByZero_of_notMem (f : H → E) {g : G} (hg : g ∉ H) :
    extendIdentityComponentByZero f g = 0 := by
  simp only [extendIdentityComponentByZero, dite_eq_right hg]

/-- A compactly supported function on the identity component has compact support after
extension by zero. -/
theorem hasCompactSupport_extendIdentityComponentByZero [T2Space G] {f : H → E}
    (hf : HasCompactSupport f) : HasCompactSupport (extendIdentityComponentByZero f) := by
  have himage := hf.image (continuous_subtype_val : Continuous (Subtype.val : H → G))
  apply himage.of_isClosed_subset isClosed_closure
  apply closure_minimal _ himage.isClosed
  intro g hg
  have hgH : g ∈ H := by
    by_contra hn
    exact hg (extendIdentityComponentByZero_of_notMem f hn)
  refine ⟨⟨g, hgH⟩, subset_closure ?_, rfl⟩
  simpa only [Function.mem_support, extendIdentityComponentByZero, dite_eq_left hgH] using hg

end Extension

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to the identity component preserves smoothness in exponential coordinates. -/
theorem contMDiff_restrict_identityComponent {n : WithTop ℕ∞} {f : G → E}
    (hf : letI := R.expChartedSpace; ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E) n f) :
    letI := R.identityComponent.expChartedSpace
    ContMDiff 𝓘(ℝ, R.identityComponent.lieAlgebra) 𝓘(ℝ, E) n (fun g : H => f g) := by
  intro g
  rw [R.identityComponent.contMDiffAt_iff_contDiffAt_mul_exp]
  have hg := R.contMDiffAt_iff_contDiffAt_mul_exp.mp (hf (g : G))
  have he := R.identityComponentLieEquiv.toLinearMap.toContinuousLinearMap.contDiff
    (n := n)
  have h := ContDiffAt.comp (0 : R.identityComponent.lieAlgebra)
    (by simpa only [ContinuousLinearMap.coe_coe, map_zero] using hg) he.contDiffAt
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun X => by
    simp only [Function.comp_apply, Subgroup.coe_mul, R.identityComponent_exp_coe]
    rfl

/-- Extension by zero of a smooth function on the identity component is smooth
for the ambient exponential charts. -/
theorem contMDiff_extendIdentityComponentByZero {n : WithTop ℕ∞} {f : H → E}
    (hf : letI := R.identityComponent.expChartedSpace
      ContMDiff 𝓘(ℝ, R.identityComponent.lieAlgebra) 𝓘(ℝ, E) n f) :
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E) n (extendIdentityComponentByZero f) := by
  intro g
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  by_cases hg : g ∈ H
  · let h : H := ⟨g, hg⟩
    let e := R.identityComponentLieEquiv
    have hs := R.identityComponent.contMDiffAt_iff_contDiffAt_mul_exp.mp (hf h)
    have he := e.symm.toLinearMap.toContinuousLinearMap.contDiff (n := n)
    have hd := ContDiffAt.comp (0 : R.lieAlgebra)
      (by simpa only [ContinuousLinearMap.coe_coe, map_zero] using hs) he.contDiffAt
    apply hd.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun X => by
      have hcoe : ((h * R.identityComponent.exp (e.symm X) : H) : G) = g * R.exp X := by
        rw [Subgroup.coe_mul, R.identityComponent_exp_coe, e.apply_symm_apply]
      simp only [Function.comp_apply, ← hcoe, extendIdentityComponentByZero_coe]
      rfl
  · have hn (X : R.lieAlgebra) : g * R.exp X ∉ H := fun hx =>
      hg (by
        simpa only [mul_inv_cancel_right] using
          (Subgroup.connectedComponentOfOne G).mul_mem hx
            ((Subgroup.connectedComponentOfOne G).inv_mem (R.exp_mem_connectedComponentOfOne X)))
    simp only [extendIdentityComponentByZero_of_notMem f (hn _)]
    exact contDiffAt_const

end Langlands.RealReductive.RealReductiveGroup
