import Langlands.AlgebraicGeometry.EtaleStratumNeighborhood
import Langlands.Topology.FrontierStratificationProof
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Order.Preorder.Finite

/-!
# Small objects of the étale site for a frontier stratification

The upper set of a single stratum gives an open neighborhood even when
several strata receive the same label. On this neighborhood, openness of
the étale map transfers the frontier condition to the point in question.
-/

open AlgebraicGeometry CategoryTheory

universe u v

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

namespace EtaleStratumNeighborhood

variable {X : Scheme.{u}} (S : Topology.FrontierStratification X)
  {I : Type v} [PartialOrder I] {F : S.Index → I}

private theorem isOpen_locus (P : S.Index → Prop)
    (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b) : IsOpen {x | P (S.label x)} := by
  apply isClosed_compl_iff.mp
  exact (S.isClosed_preimage_iff {a | ¬ P a}).mpr fun _ _ h hn hp => hn (hP h hp)

/-- At a minimal occurring label the entire sublevel set is one fibre. -/
private theorem closed_fibre (hF : Monotone F) (U : X.Etale) (i : I)
    (hmin : ∀ z : U.left, F (S.label (U.hom z)) ≤ i → i ≤ F (S.label (U.hom z))) :
    IsClosed {z : U.left | F (S.label (U.hom z)) = i} := by
  have he : {z : U.left | F (S.label (U.hom z)) = i} =
      U.hom ⁻¹' {x | F (S.label x) ≤ i} := by
    ext z
    exact ⟨fun h => le_of_eq h, fun h => le_antisymm h (hmin z h)⟩
  rw [he]
  exact (S.monotone_loci hF i).1.preimage U.hom.continuous

/-- A point below all the others in the original stratum order belongs to
any nonempty closed label fibre. -/
private theorem small_of_le (hF : Monotone F) (U : X.Etale) (y : U.left)
    (hy : ∀ z : U.left, S.label (U.hom y) ≤ S.label (U.hom z)) :
    SmallOfType (F ∘ S.label) U (F (S.label (U.hom y))) := by
  intro j
  constructor
  · rintro ⟨⟨z, hz⟩, hc⟩
    have hcl : U.hom y ∈ closure {x | S.label x = S.label (U.hom z)} := by
      rw [S.frontier]
      exact hy z
    have hpre : y ∈ closure (U.hom ⁻¹' {x | S.label x = S.label (U.hom z)}) :=
      U.hom.isOpenMap.preimage_closure_subset_closure_preimage hcl
    have hsub : U.hom ⁻¹' {x | S.label x = S.label (U.hom z)} ⊆
        {x : U.left | F (S.label (U.hom x)) = j} := fun _ hx => (congrArg F hx).trans hz
    exact Eq.symm (closure_minimal hsub hc hpre)
  · rintro rfl
    exact ⟨⟨y, rfl⟩, closed_fibre S hF U _ fun z _ => hF (hy z)⟩

private theorem neighborhood (hF : Monotone F) (U : X.Etale) (y : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U), IsOpenImmersion g.left ∧ y ∈ Set.range g.left ∧
      SmallOfType (F ∘ S.label) V (F (S.label (U.hom y))) := by
  let a := S.label (U.hom y)
  have ho := isOpen_locus S (fun b => a ≤ b) (fun _ _ h h' => h'.trans h)
  let W : U.left.Opens := ⟨_, ho.preimage U.hom.continuous⟩
  let V : X.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
  let g : V ⟶ U := MorphismProperty.Over.homMk W.ι rfl trivial
  let t : W := ⟨y, le_rfl⟩
  refine ⟨V, g, inferInstanceAs (IsOpenImmersion W.ι), ⟨t, rfl⟩, ?_⟩
  exact small_of_le S hF V t (fun z : W => z.property)

private theorem type_le (hF : Monotone F) (U : X.Etale) (i : I)
    (hU : SmallOfType (F ∘ S.label) U i) (y : U.left) : i ≤ F (S.label (U.hom y)) := by
  have hfin : (Set.range (F ∘ S.label ∘ U.hom)).Finite :=
    (Set.finite_range F).subset (Set.range_comp_subset_range _ _)
  obtain ⟨j, hj, ⟨z, hz⟩, hmin⟩ := hfin.exists_le_minimal (Set.mem_range_self y)
  have he : j = i := (hU j).mp ⟨⟨z, hz⟩, closed_fibre S hF U j
    (fun w => hmin (Set.mem_range_self w))⟩
  exact he ▸ hj

end EtaleStratumNeighborhood

open EtaleStratumNeighborhood

/-- Small étale neighborhoods exist and their types govern restriction
and the intersection of any monotone family of relation subgroups. -/
theorem etaleStratumNeighborhood : EtaleStratumNeighborhoodStatement.{u, v} := by
  intro X S I _ F hF
  refine ⟨neighborhood S hF, type_le S hF, ?_, ?_⟩
  · intro U V g i j hU hV
    obtain ⟨y, hy⟩ := ((hV j).mpr rfl).1
    have h := type_le S hF U i hU (g.left y)
    have w : g.left ≫ U.hom = V.hom := MorphismProperty.Over.w g
    rw [← Scheme.Hom.comp_apply, w] at h
    exact h.trans_eq hy
  · intro M _ N hN
    constructor
    · intro m
      exact isOpen_locus S (fun a => m ∈ N (F a)) (fun _ _ h hm => hN (hF h) hm)
    · intro U i hU
      obtain ⟨y, hy⟩ := ((hU i).mpr rfl).1
      apply le_antisymm
      · exact iInf_le_of_le y (le_of_eq (congrArg N hy))
      · exact le_iInf fun z => hN (type_le S hF U i hU z)

end Langlands.AlgebraicGeometry
