import Langlands.Algebra.HarishChandra.ChevalleyRestriction
import Langlands.Algebra.HarishChandra.RegularCorootOrbit

set_option autoImplicit false
noncomputable section

namespace Langlands.Algebra.HarishChandra

open private mem_rootReflectionGroup from Langlands.Algebra.HarishChandra.ChevalleyRestriction

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ M}
  (E : L ≃ₗ⁅ℂ⁆ M) (T : H ≃ₗ[ℂ] K) (hE : ∀ y : H, E (y : L) = (T y : M))

include E hE in
private theorem exists_reflection_transport (w : rootReflectionGroup H) :
    ∃ v : rootReflectionGroup K, ∀ ν : H →ₗ[ℂ] ℂ,
      v.val (ν.comp T.symm.toLinearMap) = (w.val ν).comp T.symm.toLinearMap := by
  obtain ⟨w, hw⟩ := w
  change ∃ v : rootReflectionGroup K, ∀ ν : H →ₗ[ℂ] ℂ,
    v.val (ν.comp T.symm.toLinearMap) = (w ν).comp T.symm.toLinearMap
  unfold rootReflectionGroup at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α,h,e,f,he,hf,hef,hh,hw⟩ := hw
    have ha : IsNormalizedCoroot α h := ⟨e,f,he,hf,hef,hh⟩
    obtain ⟨e',f',he',hf',hef',hh'⟩ := ha.map E T hE
    obtain ⟨v,hv⟩ := mem_rootReflectionGroup _ _ e' f' he' hf' hef' hh'
    refine ⟨v, fun ν => ?_⟩
    rw [hv, hw]
    ext y
    simp
  | one => exact ⟨1, fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u * v, fun ν => ?_⟩
    change u.val (v.val _) = (x (y ν)).comp T.symm.toLinearMap
    rw [hv, hu]
  | inv x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨u⁻¹, fun ν => ?_⟩
    change u.val.symm _ = (x.symm ν).comp T.symm.toLinearMap
    apply u.val.injective
    rw [u.val.apply_symm_apply, hu, x.apply_symm_apply]

private theorem inverse_transport {w u : rootReflectionGroup H} {v : rootReflectionGroup K}
    (hw : ∀ ν : H →ₗ[ℂ] ℂ, v.val (ν.comp T.symm.toLinearMap) = (w.val ν).comp T.symm.toLinearMap)
    (hv : ∀ μ : K →ₗ[ℂ] ℂ, u.val (μ.comp T.toLinearMap) = (v.val μ).comp T.toLinearMap) : u = w := by
  have h (ν : H →ₗ[ℂ] ℂ) : (ν.comp T.symm.toLinearMap).comp T.toLinearMap = ν := by ext; simp
  refine Subtype.ext (LinearEquiv.ext fun ν => ?_)
  have he := hv (ν.comp T.symm.toLinearMap)
  rw [h, hw, h] at he
  exact he

private theorem symm_transport (E : L ≃ₗ⁅ℂ⁆ M) (T : H ≃ₗ[ℂ] K)
    (hE : ∀ y : H, E (y : L) = (T y : M)) (x : K) : E.symm (x : M) = (T.symm x : L) := by
  apply E.toLinearEquiv.injective
  change E (E.symm (x : M)) = E (T.symm x : L)
  rw [E.apply_symm_apply, hE, T.apply_symm_apply]

/-- Conjugate the two reflection groups by transport of Cartan parameters. -/
def rootReflectionGroupCongr : rootReflectionGroup H ≃* rootReflectionGroup K where
  toFun w := (exists_reflection_transport E T hE w).choose
  invFun v := (exists_reflection_transport E.symm T.symm (symm_transport E T hE) v).choose
  left_inv w := inverse_transport T (exists_reflection_transport E T hE w).choose_spec
    (exists_reflection_transport E.symm T.symm (symm_transport E T hE) _).choose_spec
  right_inv v := inverse_transport T.symm
    (exists_reflection_transport E.symm T.symm (symm_transport E T hE) v).choose_spec
    (exists_reflection_transport E T hE _).choose_spec
  map_mul' w v := by
    let f := fun w => (exists_reflection_transport E T hE w).choose
    have hf (w) := (exists_reflection_transport E T hE w).choose_spec
    refine Subtype.ext (LinearEquiv.ext fun μ => ?_)
    let ν := μ.comp T.toLinearMap
    have he : μ = ν.comp T.symm.toLinearMap := by ext; simp [ν]
    change (f (w*v)).val μ = (f w).val ((f v).val μ)
    rw [he, hf, hf, hf]
    rfl

theorem rootReflectionGroupCongr_apply (w : rootReflectionGroup H) {ν : H →ₗ[ℂ] ℂ}
    {μ : K →ₗ[ℂ] ℂ} (h : ∀ x, μ (T x) = ν x) (x : H) :
    (rootReflectionGroupCongr E T hE w).val μ (T x) = w.val ν x := by
  have he : μ = ν.comp T.symm.toLinearMap := by
    ext y
    obtain ⟨z,rfl⟩ := T.surjective y
    simp [h]
  rw [he, show (rootReflectionGroupCongr E T hE w).val (ν.comp T.symm.toLinearMap) =
      (w.val ν).comp T.symm.toLinearMap from (exists_reflection_transport E T hE w).choose_spec ν]
  simp

end Langlands.Algebra.HarishChandra
