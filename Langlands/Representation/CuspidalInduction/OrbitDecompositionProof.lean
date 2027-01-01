import Langlands.Representation.CuspidalInduction.OrbitAssembly

/-! Orbit and stabilizer consequences for the generated subrepresentation. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Induction MulAction DirectSum
open scoped Classical
universe k u t w
variable {κ : Type k} [Field κ] {G : Type u} [Group G]
    {X : Type t} [MulAction G X] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {P : X → Module.End κ V}

namespace SeparatedFamily
variable (s : SeparatedFamily π P)

theorem generated_empty (h : IsEmpty (Active P)) : s.generated.toSubmodule = ⊥ :=
  bot_unique (iSup_le fun x => isEmptyElim x)

theorem generated_nonempty (irr : s.generated.toRepresentation.IsIrreducible) :
    Nonempty (Active P) := by
  by_contra h
  have eq := s.generated_empty (not_nonempty_iff.mp h)
  apply (top_ne_bot : (⊤ : Subrepresentation s.generated.toRepresentation) ≠ ⊥)
  apply Subrepresentation.ext
  apply le_antisymm
  · intro w _
    have hw : w.val ∈ (⊥ : Submodule κ V) := eq.le w.property
    exact (Submodule.mem_bot κ).mpr (Subtype.ext ((Submodule.mem_bot κ).mp hw))
  · exact bot_le

/-- Test containment using one nonzero vector in the generated space. -/
theorem generated_le_of_orbit (irr : s.generated.toRepresentation.IsIrreducible)
    {v : V} (hv : v ∈ s.generated.toSubmodule) (ne : v ≠ 0)
    (T : Submodule κ V) (hT : ∀ g, π g v ∈ T) : s.generated.toSubmodule ≤ T := by
  let w : s.generated.toSubmodule := ⟨v,hv⟩
  have nz : w ≠ 0 := fun e => ne (congrArg Subtype.val e)
  have le : (⊤ : Submodule κ s.generated.toSubmodule) ≤ T.comap s.generated.toSubmodule.subtype := by
    rw [← span_range_orbit_eq_top irr nz]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hT g
  exact fun a ha => le (show (⟨a,ha⟩ : s.generated.toSubmodule) ∈
    (⊤ : Submodule κ s.generated.toSubmodule) from Submodule.mem_top)

theorem generated_single_orbit (irr : s.generated.toRepresentation.IsIrreducible) :
    Subsingleton (ActiveOrbits G P) := by
  constructor
  intro i j
  obtain ⟨y,rfl⟩ := Quotient.exists_rep i
  obtain ⟨x,rfl⟩ := Quotient.exists_rep j
  apply Quotient.sound
  change ∃ g : G, g • x.val = y.val
  by_contra! hn
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.range_eq_bot.mp x.property)
  have le := s.generated_le_of_orbit irr (s.mem_generated x hv) nv (P y.val).ker
    (fun g => LinearMap.mem_ker.mpr ((s.separates x.val).kills _ _ _ hv (hn g)))
  apply y.property
  apply LinearMap.ext
  intro u
  exact (s.idempotent y.val u).symm.trans (LinearMap.mem_ker.mp
    (le (s.mem_generated y (LinearMap.mem_range_self _ u))))

theorem generated_fiber_simple (irr : s.generated.toRepresentation.IsIrreducible)
    (x : Active P) : (s.fiber x.val).toRepresentation.IsIrreducible := by
  let W := s.fiber x.val
  refine (isSimpleOrder_iff _).2 ⟨?_,?_⟩
  · obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.range_eq_bot.mp x.property)
    refine ⟨⊤,⊥,?_⟩
    intro e
    have mem : (⟨v,hv⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation) :=
      Submodule.mem_top
    rw [e] at mem
    exact nv (congrArg Subtype.val ((Submodule.mem_bot κ).mp mem))
  intro U
  by_cases h : U.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.ext h)
  right
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let S := U.toSubmodule.map W.toSubmodule.subtype
  have le : s.generated.toSubmodule ≤ S.comap (P x.val) := by
    apply s.generated_le_of_orbit irr (s.mem_generated x v.property)
      (fun e => nv (Subtype.ext e))
    intro g
    change P x.val (π g v.val) ∈ S
    by_cases hg : g • x.val = x.val
    · have fix := (s.separates x.val).fixes g _ v.property
      rw [hg] at fix
      rw [fix]
      let a : stabilizer G x.val := ⟨g,mem_stabilizer_iff.mpr hg⟩
      exact ⟨W.toRepresentation a v,U.apply_mem_toSubmodule a hv,rfl⟩
    rw [(s.separates x.val).kills _ _ _ v.property hg]
    exact S.zero_mem
  apply Subrepresentation.ext
  apply top_unique
  intro a _
  have mem : P x.val a.val ∈ S := le (s.mem_generated x a.property)
  have fix : P x.val a.val = a.val := by
    obtain ⟨w,hw⟩ := a.property
    rw [← hw,s.idempotent]
  rw [fix] at mem
  obtain ⟨z,hz,ez⟩ := mem
  exact (show z = a from Subtype.ext ez) ▸ hz

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem orbit_consequences (sm : IsSmooth π) (op : ∀ x : X, IsOpen (stabilizer G x : Set G)) :
    s.OrbitConsequences op := by
  refine ⟨s.generated_empty,fun irr => ⟨s.generated_nonempty irr,s.generated_single_orbit irr,
    s.generated_fiber_simple irr⟩,?_⟩
  intro top one x
  refine ⟨s.orbit_injective op x,?_⟩
  change Function.Surjective (inducedInclusion π _ (op x.val) (s.fiber x.val)).toLinearMap
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← top]
  refine iSup_le fun y => ?_
  have eq : (Quotient.mk _ y : ActiveOrbits G P) = Quotient.mk _ x := one.elim _ _
  obtain ⟨g,hg⟩ := (show ∃ g : G, g • x.val = y.val from Quotient.exact eq)
  rw [← hg]
  exact s.translate_in_image op sm x g

end SeparatedFamily

theorem discreteOrbitDecomposition : DiscreteOrbitDecompositionStatement.{k,u,t,w} := by
  intro κ _ G _ _ _ X _ _ V _ _ π P seg sm arcs hd eq idem convex op
  let s := separated_of_discrete arcs hd eq idem convex
  exact ⟨s,s.decomposes op sm,s.orbit_consequences sm op⟩

end CuspidalInduction
