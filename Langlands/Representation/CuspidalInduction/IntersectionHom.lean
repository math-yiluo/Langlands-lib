import Langlands.Representation.CuspidalInduction.FullIntertwining

/-! Compare the quantified equivariance condition with the actual
intertwiner space for the subgroup J ∩ g⁻¹ L g. -/
noncomputable section
namespace CuspidalInduction.Inertia
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u a b
variable {G : Type u} [Group G] {J L : Subgroup G}
    {U : Type a} [AddCommGroup U] [Module κ U]
    {V : Type b} [AddCommGroup V] [Module κ V]

def overlapGroup (g : G) (J L : Subgroup G) : Subgroup G :=
  J ⊓ L.comap (MulAut.conj g).toMonoidHom

def sourceHom (g : G) (J L : Subgroup G) : overlapGroup g J L →* J :=
  Subgroup.inclusion inf_le_left

def targetHom (g : G) (J L : Subgroup G) : overlapGroup g J L →* L :=
  ((MulAut.conj g).toMonoidHom.comp (overlapGroup g J L).subtype).codRestrict L
    (fun t => t.property.2)

variable (g : G) (ρ : Representation κ J U) (τ : Representation κ L V)

theorem on_overlap (f : U →ₗ[κ] V) :
    (∀ j : J, ∀ l : L, l.val = g*j.val*g⁻¹ → ∀ u, f (ρ j u) = τ l (f u)) ↔
    ∀ t : overlapGroup g J L, ∀ u, f (ρ (sourceHom g J L t) u) = τ (targetHom g J L t) (f u) := by
  refine ⟨fun h t => h _ _ rfl,?_⟩
  intro h j l e u
  let t : overlapGroup g J L :=
    ⟨j.val,j.property,show g*j.val*g⁻¹ ∈ L from e ▸ l.property⟩
  have h' := h t u
  rw [show targetHom g J L t = l from Subtype.ext e.symm] at h'
  exact h'

theorem intersection_hom :
    IntertwinesAt g ρ τ ↔ Nontrivial
      (Representation.IntertwiningMap (ρ.comp (sourceHom g J L)) (τ.comp (targetHom g J L))) := by
  constructor
  · rintro ⟨f,ne,h⟩
    let F : Representation.IntertwiningMap (ρ.comp (sourceHom g J L)) (τ.comp (targetHom g J L)) :=
      { toLinearMap := f
        isIntertwining' t := LinearMap.ext ((on_overlap g ρ τ f).mp h t) }
    exact nontrivial_of_ne F 0 (fun e => ne (congrArg Representation.IntertwiningMap.toLinearMap e))
  intro nt
  obtain ⟨F,nF⟩ := exists_ne (0 : Representation.IntertwiningMap (ρ.comp (sourceHom g J L))
    (τ.comp (targetHom g J L)))
  refine ⟨F.toLinearMap,fun e => nF ?_,(on_overlap g ρ τ _).mpr (fun t => F.isIntertwining _ _ t)⟩
  ext u
  exact LinearMap.congr_fun e u

end CuspidalInduction.Inertia
