import Langlands.Representation.CuspidalInduction.OrbitTrace
import Langlands.Representation.CuspidalInduction.Consequences
import Langlands.Representation.CuspidalInduction.PointOrbit

/-! Intertwining on the common subgroup before any conjugacy of
subgroups is known. The test may be restricted to a compact subgroup
of the source. This also permits full noncompact point stabilizers. -/
noncomputable section
namespace CuspidalInduction.Inertia
universe uk
variable {κ : Type uk} [Field κ]
open Langlands MulAction
universe u v w a b
variable {G : Type u} [Group G] {J L K : Subgroup G}
    {U : Type a} [AddCommGroup U] [Module κ U]
    {W : Type b} [AddCommGroup W] [Module κ W]
    {ρ : Representation κ J U} {τ : Representation κ L W} {g : G}

def IntertwinesAt (g : G) (ρ : Representation κ J U) (τ : Representation κ L W) : Prop :=
  ∃ f : U →ₗ[κ] W, f ≠ 0 ∧
    ∀ j : J, ∀ l : L, l.val = g * j.val * g⁻¹ → ∀ u, f (ρ j u) = τ l (f u)

end CuspidalInduction.Inertia

section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Inertia MulAction
open scoped NNReal
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {P : X → Module.End κ V}

theorem SeparatedFamily.move_intertwines (s : SeparatedFamily π P) {x y : X} (hx : P x ≠ 0)
    (g : G) (m : g • x = y) :
    IntertwinesAt g (s.fiber x).toRepresentation (s.fiber y).toRepresentation := by
  let f := (π g).comp (s.fiber x).toSubmodule.subtype
  have mem (v : (s.fiber x).toSubmodule) : f v ∈ (s.fiber y).toSubmodule := by
    change π g v.val ∈ (P y).range
    rw [← m,← s.translate]
    exact ⟨v.val,v.property,rfl⟩
  let F := f.codRestrict (s.fiber y).toSubmodule mem
  refine ⟨F,?_,?_⟩
  · intro e
    apply hx
    apply LinearMap.ext
    intro v
    let w : (s.fiber x).toSubmodule := ⟨P x v,⟨v,rfl⟩⟩
    have h : π g (P x v) = 0 := congrArg Subtype.val (LinearMap.congr_fun e w)
    have h' := congrArg (π g⁻¹) h
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at h'
    exact h'
  intro j l e v
  apply Subtype.ext
  change π g (π j.val v.val) = π l.val (π g v.val)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,e,inv_mul_cancel_right]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit sum has one summand at each point. Its projection onto the
original target recovers the map without dividing by the orbit cardinality. -/
theorem SeparatedFamily.full_intertwining (s : SeparatedFamily π P) {x : X}
    (hi : π.IsIrreducible) (hx : P x ≠ 0) (sm : IsSmooth π)
    (op : ∀ t : X, IsOpen (stabilizer G t : Set G))
    (natural : ∀ e : π.Equiv π, transport e (locus P) = locus P)
    {Z : Subgroup G} (triv : ∀ t : X, Z ≤ stabilizer G t)
    (cp : Cover.CompactModulo Z (stabilizer G x : Set G))
    (y : X) (g : G) :
    IntertwinesAt g (s.fiber x).toRepresentation (s.fiber y).toRepresentation ↔ g • x = y := by
  refine ⟨?_,s.move_intertwines hx g⟩
  rintro ⟨f,nf,eq⟩
  by_contra ne
  let H := stabilizer G x
  let z := g⁻¹ • y
  have nz : z ≠ x := by
    intro e
    apply ne
    rw [← e]
    exact smul_inv_smul g y
  let T := (π g⁻¹).comp ((s.fiber y).toSubmodule.subtype.comp f)
  have fixed (t : H) (ht : t • z = z) (u : (s.fiber x).toSubmodule) :
      T ((s.fiber x).toRepresentation t u) = π t.val (T u) := by
    have hh : g * t.val * g⁻¹ ∈ stabilizer G y := by
      apply mem_stabilizer_iff.mpr
      rw [mul_smul,mul_smul]
      change g • (t • z) = y
      rw [ht]
      exact smul_inv_smul g y
    let l : stabilizer G y := ⟨_,hh⟩
    change π g⁻¹ (f ((s.fiber x).toRepresentation t u)).val = π t.val (π g⁻¹ (f u).val)
    rw [eq t l rfl]
    change π g⁻¹ (π (g * t.val * g⁻¹) (f u).val) = _
    rw [← Module.End.mul_apply,← map_mul,mul_assoc g,inv_mul_cancel_left,
        map_mul,Module.End.mul_apply]
  have into (u : (s.fiber x).toSubmodule) : P z (T u) = T u := by
    obtain ⟨w,hw⟩ := (f u).property
    change P (g⁻¹ • y) (π g⁻¹ (f u).val) = π g⁻¹ (f u).val
    rw [s.equivariant,← hw,s.idempotent]
  have d : SeparatedFamily (π.comp H.subtype) P :=
    ⟨fun t => s.equivariant t.val,s.idempotent,s.orthogonal⟩
  obtain ⟨R,hR,pr⟩ := d.orbit_sum (s.fiber x).toRepresentation
    (cp.finite_orbit z (triv _) (op _)) T fixed into
  let F : (s.fiber x).toRepresentation.IntertwiningMap (π.comp H.subtype) :=
    { toLinearMap := R, isIntertwining' := fun t => LinearMap.ext (hR t) }
  apply nf
  apply LinearMap.ext
  intro u
  obtain ⟨w,hw⟩ := s.hom_mem hi hx natural sm (op x) F u
  have zero : π g⁻¹ (f u).val = 0 := by
    change T u = 0
    rw [← pr]
    exact (congrArg (P z) (show P x w = R u from hw).symm).trans (s.orthogonal z x nz w)
  have e := congrArg (π g) zero
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_zero] at e
  exact Subtype.ext e

end CuspidalInduction
end
