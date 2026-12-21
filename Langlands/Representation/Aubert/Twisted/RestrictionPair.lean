import Langlands.Representation.Aubert.Twisted.InducedSupports
import Langlands.Representation.Category.FiniteIndexRestriction
import Mathlib.LinearAlgebra.Projection

/-! # Exchanged supports from reducible restriction at index two -/

noncomputable section
namespace Langlands.Aubert.Twisted.IndexTwo

universe g v
variable {G : Type g} [Group G] {H : Subgroup G} (D : IndexTwo H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) (S : Subrepresentation (ρ.comp H.subtype))

/-- The translate of a subrepresentation of the restriction by the involution. -/
def other : Subrepresentation (ρ.comp H.subtype) where
  toSubmodule := S.toSubmodule.comap (ρ D.ε)
  apply_mem_toSubmodule h x hx := by
    change ρ D.ε (ρ h x) ∈ S
    rw [D.restrict_epsilon]
    exact S.apply_mem_toSubmodule (D.conjugation h) hx

include D hρ in
private theorem trivial_of_stable (h : ∀ x ∈ S, ρ D.ε x ∈ S) :
    S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤ := by
  let A : Subrepresentation ρ := {
    toSubmodule := S.toSubmodule
    apply_mem_toSubmodule g x hx := by
      rcases D.mem_or g with hg | hg
      · exact S.apply_mem_toSubmodule ⟨g,hg⟩ hx
      · have e : ρ (g * D.ε) (ρ D.ε x) ∈ S := S.apply_mem_toSubmodule ⟨_,hg⟩ (h x hx)
        rwa [← Module.End.mul_apply, ← map_mul, D.mul_mul_self] at e }
  rcases hρ.eq_bot_or_eq_top A with ha | ha
  · exact Or.inl (congrArg Subrepresentation.toSubmodule ha)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule ha)

variable (hn : S ≠ ⊥) (hp : S ≠ ⊤)

include hρ hn hp in
/-- A nonzero proper subrepresentation and its translate are complementary. -/
theorem isCompl_other : IsCompl S.toSubmodule (D.other S).toSubmodule := by
  constructor
  · apply disjoint_iff.mpr
    apply (D.trivial_of_stable hρ (S ⊓ D.other S) (by
      intro x hx
      exact ⟨hx.2, show ρ D.ε (ρ D.ε x) ∈ S by rw [D.epsilon_epsilon]; exact hx.1⟩)).resolve_right
    intro h
    apply hp
    apply Subrepresentation.toSubmodule_injective
    exact top_unique (h ▸ (inf_le_left : S.toSubmodule ⊓ (D.other S).toSubmodule ≤ S.toSubmodule))
  · apply codisjoint_iff.mpr
    apply (D.trivial_of_stable hρ (S ⊔ D.other S) (by
      intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, hz, _, show ρ D.ε (ρ D.ε y) ∈ S by
        rw [D.epsilon_epsilon]; exact hy, add_comm _ _⟩)).resolve_left
    intro h
    apply hn
    apply Subrepresentation.toSubmodule_injective
    exact bot_unique (h ▸ (le_sup_left : S.toSubmodule ≤ S.toSubmodule ⊔ (D.other S).toSubmodule))

include D hρ hn hp in
/-- In particular every such first summand is irreducible. -/
theorem irreducible_first : S.toRepresentation.IsIrreducible := by
  apply FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom
  refine ⟨hn, fun R h => ?_⟩
  by_contra hr
  have c := D.isCompl_other hρ S hn hp
  have d := D.isCompl_other hρ R hr (ne_of_lt (h.trans_le le_top))
  apply h.not_ge
  intro x hx
  have ht : x ∈ R.toSubmodule ⊔ (D.other R).toSubmodule := by rw [d.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
  have hz' : z ∈ (D.other S).toSubmodule := h.le (show ρ D.ε z ∈ R from hz)
  have e := Submodule.projection_apply_of_mem_left c hx
  rw [map_add, Submodule.projection_apply_of_mem_left c (h.le hy),
    Submodule.projection_apply_of_mem_right c hz', add_zero] at e
  exact e ▸ hy

/-- Use projection along the translate to split the actual restriction. -/
def restrictionPair : D.SupportModel ρ S.toRepresentation := by
  have c := D.isCompl_other hρ S hn hp
  let p := S.toSubmodule.projection (D.other S).toSubmodule c
  have decomp (x : V) : ∃ y ∈ S.toSubmodule, ∃ z ∈ (D.other S).toSubmodule, y + z = x := by
    apply Submodule.mem_sup.mp
    rw [c.sup_eq_top]
    trivial
  have project (y z : V) (hy : y ∈ S.toSubmodule) (hz : z ∈ (D.other S).toSubmodule) :
      p (y + z) = y := by
    rw [map_add, Submodule.projection_apply_of_mem_left c hy,
      Submodule.projection_apply_of_mem_right c hz, add_zero]
  have comm (a : H) (x : V) : p (ρ a x) = ρ a (p x) := by
    obtain ⟨y,hy,z,hz,rfl⟩ := decomp x
    rw [map_add, project y z hy hz]
    exact project _ _ (S.apply_mem_toSubmodule a hy) ((D.other S).apply_mem_toSubmodule a hz)
  have total (x : V) : p x + ρ D.ε (p (ρ D.ε x)) = x := by
    obtain ⟨y,hy,z,hz,rfl⟩ := decomp x
    have he : ρ D.ε y ∈ (D.other S).toSubmodule := by
      change ρ D.ε (ρ D.ε y) ∈ S
      rwa [D.epsilon_epsilon]
    rw [project y z hy hz, map_add, add_comm (ρ D.ε y), project _ _ hz he, D.epsilon_epsilon]
  exact {
    proj := ⟨p, comm, fun _ => Submodule.projection_apply_of_mem_left c
      (Submodule.projection_apply_mem c _), total⟩
    inc := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
    res := ⟨S.toSubmodule.projectionOnto _ c, fun a => LinearMap.ext fun x => Subtype.ext (comm a x)⟩
    retract := Submodule.projectionOnto_apply_left c
    composite := fun _ => rfl }

include hρ in
/-- Reducibility of the restriction supplies a nonzero proper subrepresentation. -/
theorem exists_first (hr : ¬ Representation.IsIrreducible (ρ.comp H.subtype)) :
    ∃ S : Subrepresentation (ρ.comp H.subtype), S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_contra! h
  apply hr
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun S => or_iff_not_imp_left.mpr (h S) }
  intro he
  have hs := congrArg Subrepresentation.toSubmodule he
  exact IsSimpleOrder.bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective hs)

include hρ in
/-- A full irreducible with reducible restriction is fixed by the quotient twist. -/
def twistOfReducible (hr : ¬ Representation.IsIrreducible (ρ.comp H.subtype)) :
    ρ.Equiv (Langlands.twist D.character ρ) := by
  let S := Classical.choose (exists_first hρ hr)
  have hs := Classical.choose_spec (exists_first hρ hr)
  exact (D.restrictionPair hρ S hs.1 hs.2).proj.twistEquiv

end Langlands.Aubert.Twisted.IndexTwo
