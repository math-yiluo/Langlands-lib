import Langlands.Representation.CuspidalInduction.Initial
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
universe u v w
variable {G : Type u} [Group G] {X : Type v} {V : Type w}
    [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {P : X → Module.End κ V}

def Equivariant [MulAction G X] (π : Representation κ G V) (P : X → Module.End κ V) : Prop :=
  ∀ (g : G) x v, P (g • x) (π g v) = π g (P x v)

theorem detected [MulAction G X] (irr : π.IsIrreducible) (equiv : Equivariant π P)
    (nonzero : ∃ x, P x ≠ 0) (v : V) (vanish : ∀ x, P x v = 0) : v = 0 := by
  let _ : π.IsIrreducible := irr
  let U : Subrepresentation π :=
    { toSubmodule := ⨅ x, LinearMap.ker (P x)
      apply_mem_toSubmodule := by
        intro g a ha
        rw [Submodule.mem_iInf] at ha ⊢
        intro y
        obtain ⟨x,rfl⟩ := MulAction.surjective g y
        rw [LinearMap.mem_ker,equiv,LinearMap.mem_ker.mp (ha x),map_zero] }
  rcases eq_bot_or_eq_top U with e | e
  · have h : v ∈ U.toSubmodule := by
      change v ∈ ⨅ x, LinearMap.ker (P x)
      rw [Submodule.mem_iInf]
      exact fun x => vanish x
    rw [e] at h
    exact (Submodule.mem_bot κ).mp h
  obtain ⟨x,hx⟩ := nonzero
  exfalso
  apply hx
  apply LinearMap.ext
  intro a
  have h : a ∈ U.toSubmodule := by rw [e]; exact Submodule.mem_top
  change a ∈ ⨅ x, LinearMap.ker (P x) at h
  rw [Submodule.mem_iInf] at h
  exact h x

end CuspidalInduction
