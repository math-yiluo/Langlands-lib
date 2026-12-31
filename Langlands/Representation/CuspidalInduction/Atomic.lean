import Langlands.Representation.CuspidalInduction.FullSpace
/-! A simple submodule in a sum of fully invariant spaces lies in
one of them. This version also works for an empty indexing set and for
representation spaces in a universe larger than the group. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

theorem split_sub [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]
    (S : Subrepresentation π) :
    ∃ R : Module.End κ V, CommutesWith π R ∧ (∀ v, R v ∈ S) ∧ (∀ v ∈ S, R v = v) := by
  obtain ⟨r,hr⟩ := IsSemisimpleModule.extension_property S.asSubmodule.subtype
    S.asSubmodule.injective_subtype (LinearMap.id : Module.End (MonoidAlgebra κ G) S.asSubmodule)
  let a := S.asSubmodule.subtype.comp r
  let f := (_root_.Representation.IntertwiningMap.equivLinearMapAsModule π π).symm a
  refine ⟨f.toLinearMap,fun g => f.isIntertwining _ _ g,fun v => (r v).property,?_⟩
  intro v hv
  exact congrArg Subtype.val (LinearMap.congr_fun hr (⟨v,hv⟩ : S.asSubmodule))

namespace Full
variable {S : Subrepresentation π} {W : Submodule κ V}

def sub (h : Full π W) : Subrepresentation π :=
  ⟨W,fun g _ hv => h.stable g _ hv⟩

theorem contains_of_inter (h : Full π W) (simple : IsAtom S)
    {x : V} (hx : x ∈ S) (hw : x ∈ W) (ne : x ≠ 0) : S.toSubmodule ≤ W := by
  have e : S ≤ h.sub := by
    by_contra hn
    have lt : S ⊓ h.sub < S := lt_of_le_of_ne inf_le_left
      (fun e => hn (e ▸ (show S ⊓ h.sub ≤ h.sub from inf_le_right)))
    have hm : x ∈ S ⊓ h.sub := ⟨hx,hw⟩
    rw [simple.2 _ lt] at hm
    exact ne ((Submodule.mem_bot κ).mp hm)
  exact e

theorem member [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]
    {I : Type w} {Y : I → Submodule κ V} (hy : ∀ i, Full π (Y i))
    (simple : IsAtom S) :
    S.toSubmodule ≤ ⨆ i, Y i ↔ ∃ i, S.toSubmodule ≤ Y i := by
  constructor
  · intro le
    by_contra hn
    obtain ⟨R,hr,into,fixes⟩ := split_sub S
    have kill : (⨆ i, Y i) ≤ R.ker := by
      refine iSup_le fun i x hx => ?_
      rw [LinearMap.mem_ker]
      exact by_contra fun h => hn ⟨i,(hy i).contains_of_inter simple (into x) ((hy i).all R hr x hx) h⟩
    apply simple.1
    apply bot_unique
    intro x hx
    exact (Submodule.mem_bot κ).mpr ((fixes x hx).symm.trans (kill (le hx)))
  rintro ⟨i,hi⟩
  exact hi.trans (le_iSup Y i)

end Full

namespace Central
variable {S : Subrepresentation π} {P : Module.End κ V}

theorem preserves [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]
    (h : Central π P) (U : Subrepresentation π) {x : V} (hx : x ∈ U) : P x ∈ U := by
  obtain ⟨R,hr,into,fixes⟩ := split_sub U
  have e := h.commutes R hr x
  rw [fixes x hx] at e
  exact e.symm ▸ into (P x)

theorem acts_on_atom [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]
    (h : Central π P) (simple : IsAtom S) :
    (∀ x ∈ S, P x = x) ∨ (∀ x ∈ S, P x = 0) := by
  by_cases le : S.toSubmodule ≤ P.range
  · exact Or.inl fun _ hx => h.fixes (le hx)
  exact Or.inr fun x hx => by_contra fun ne =>
    le (h.full.contains_of_inter simple (h.preserves S hx) ⟨x,rfl⟩ ne)

theorem detects [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]
    (h : Central π P) (simple : IsAtom S) :
    S.toSubmodule ≤ P.range ↔ ∃ x ∈ S, P x ≠ 0 := by
  constructor
  · intro le
    have hn : S.toSubmodule ≠ ⊥ := fun e => simple.1 (_root_.Subrepresentation.ext e)
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨x,hx,fun hz => hne ((h.fixes (le hx)).symm.trans hz)⟩
  rintro ⟨x,hx,hne⟩
  exact h.full.contains_of_inter simple (h.preserves S hx) ⟨x,rfl⟩ hne

end Central
end CuspidalInduction
