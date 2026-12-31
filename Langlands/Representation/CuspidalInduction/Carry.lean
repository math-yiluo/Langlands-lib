import Langlands.Representation.CuspidalInduction.Purify

/-! Compatibility of canonical central projections under group transport
and arbitrary equivalences of the representation. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u u' v v' w w'
variable {G : Type u} [Group G] {H : Type u'} [Group H]
    {V : Type v} [AddCommGroup V] [Module κ V]
    {W : Type v'} [AddCommGroup W] [Module κ W]
    {π : Representation κ G V} {σ : Representation κ H W}

structure Carries (π : Representation κ G V) (σ : Representation κ H W)
    (a : V ≃ₗ[κ] W) : Prop where
  fwd : ∀ g, ∃ h, ∀ v, a (π g v) = σ h (a v)
  rev : ∀ h, ∃ g, ∀ v, a (π g v) = σ h (a v)

namespace Carries
variable {a : V ≃ₗ[κ] W} (h : Carries π σ a)

include h in
theorem symm : Carries σ π a.symm := by
  have rev (g : G) (k : H) (e : ∀ v, a (π g v) = σ k (a v)) (w : W) :
      a.symm (σ k w) = π g (a.symm w) := by
    apply a.injective
    rw [LinearEquiv.apply_symm_apply,e,LinearEquiv.apply_symm_apply]
  constructor
  · intro k
    obtain ⟨g,hg⟩ := h.rev k
    exact ⟨g,rev g k hg⟩
  intro g
  obtain ⟨k,hk⟩ := h.fwd g
  exact ⟨k,rev g k hk⟩

include h in
theorem pull {T : Module.End κ W} (ht : CommutesWith σ T) :
    CommutesWith π (a.symm.toLinearMap.comp (T.comp a.toLinearMap)) := by
  intro g v
  obtain ⟨k,e⟩ := h.fwd g
  apply a.injective
  change a (a.symm (T (a (π g v)))) = a (π g (a.symm (T (a v))))
  rw [LinearEquiv.apply_symm_apply,e,e,LinearEquiv.apply_symm_apply,ht k]

include h in
theorem push {P : Module.End κ V} (hp : Central π P) :
    Central σ (a.toLinearMap.comp (P.comp a.symm.toLinearMap)) := by
  refine ⟨h.symm.pull hp.equivariant,?_,?_⟩
  · intro w
    change a (P (a.symm (a (P (a.symm w))))) = _
    rw [LinearEquiv.symm_apply_apply,hp.idem]
    rfl
  intro T ht w
  have e := hp.commutes _ (h.pull ht) (a.symm w)
  change P (a.symm (T (a (a.symm w)))) = a.symm (T (a (P (a.symm w)))) at e
  rw [LinearEquiv.apply_symm_apply] at e
  change a (P (a.symm (T w))) = T (a (P (a.symm w)))
  rw [e,LinearEquiv.apply_symm_apply]

include h in
theorem transport {P : Module.End κ V} {Q : Module.End κ W}
    (hp : Central π P) (hq : Central σ Q)
    (fwd : ∀ v ∈ P.range, a v ∈ Q.range)
    (rev : ∀ w ∈ Q.range, a.symm w ∈ P.range) (v : V) : a (P v) = Q (a v) := by
  have he := (h.push hp).unique hq (by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact fwd _ ⟨a.symm x,rfl⟩
    intro w hw
    refine ⟨w,?_⟩
    change a (P (a.symm w)) = w
    rw [hp.fixes (rev _ hw),LinearEquiv.apply_symm_apply])
  have e := LinearMap.congr_fun he (a v)
  change a (P (a.symm (a v))) = Q (a v) at e
  rwa [LinearEquiv.symm_apply_apply] at e

end Carries

section Translation
variable {K J : Subgroup G}

def translateBy (π : Representation κ G V) (g : G) : V ≃ₗ[κ] V where
  toLinearMap := π g
  invFun := π g⁻¹
  left_inv v := by
    change π g⁻¹ (π g v) = v
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  right_inv v := by
    change π g (π g⁻¹ v) = v
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem conjugate_action (g : G) (eq : ∀ k, k ∈ K ↔ g*k*g⁻¹ ∈ J) :
    Carries (π.comp K.subtype) (π.comp J.subtype) (translateBy π g) := by
  have hm (k : G) (v : V) : π g (π k v) = π (g*k*g⁻¹) (π g v) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
  refine ⟨fun k => ⟨⟨_,(eq _).mp k.property⟩,hm k.val⟩,?_⟩
  intro j
  have he : g*(g⁻¹*j.val*g)*g⁻¹ = j.val := by simp [mul_assoc]
  refine ⟨⟨_,(eq _).mpr (by rw [he];exact j.property)⟩,?_⟩
  intro v
  exact (hm (g⁻¹*j.val*g) v).trans (congrArg (fun x => π x (π g v)) he)

end Translation
end CuspidalInduction
