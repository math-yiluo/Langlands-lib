import Langlands.Representation.CuspidalInduction.UnionDepth

noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
universe k u v t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type v} [Group E] [TopologicalSpace E] {T : Type t}
    {V : Type w} [AddCommGroup V] [Module κ V]
    {Y : Type z} [AddCommGroup Y] [Module κ Y]
    {q : E →* G} {π : Representation κ E V} {σ : Representation κ E Y}
    {K : T → ℝ≥0 → Subgroup G}

variable [IsTopologicalGroup E] [MulAction G T] {μ : Subgroup κˣ}
    (e : q.ker ≃* μ)

/-- The inducing subspace for the specified scalar subgroup, on the
full inverse image of the point stabilizer. -/
def GenuineOrbit (e : q.ker ≃* μ) (K : T → ℝ≥0 → Subgroup G)
    (π : Representation κ E V) {r : ℝ≥0} (j : At K q r)
    (O : Set (T × Submodule κ V)) : Prop :=
  letI := MulAction.compHom T q
  ∃ x : T, let H := MulAction.stabilizer E x
    H = (MulAction.stabilizer G x).comap q ∧
    ∃ (ho : IsOpen (H : Set E)) (W : Subrepresentation (π.comp H.subtype)),
      W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≤ fixedVectors π (j.restrict.lift x).range ∧
      FiniteDimensional κ W.toSubmodule ∧ IsSmooth W.toRepresentation ∧
      W.toRepresentation.IsIrreducible ∧
      (∀ ζ : μ, ∃ hz : (e.symm ζ).val ∈ H, ∀ w : W.toSubmodule,
        W.toRepresentation ⟨_,hz⟩ w = (ζ.val : κ) • w) ∧
      Function.Bijective (inducedInclusion π H ho W) ∧
      Function.Bijective (LeftModel.sum H W) ∧ O = orbitOf π x W.toSubmodule

variable [TopologicalSpace T] {D : DepthGeometry G T}
    {pairs : Subgroup G → Subgroup G → Prop}
    (s : SmallChoice D pairs (character e)) (A : SmoothRep.{k,v,w} κ E)
    (h : GenuineCuspidal pairs (character e) A)

theorem selected_orbit {r : ℝ≥0} (j : At D.K q r)
    (least : IsLeast (levelsAt D.K q A.representation) r)
    (occ : Present (K := D.K) j A.representation) :
    GenuineOrbit e D.K A.representation j (selected s A h) := by
  rw [levels_eq] at least
  have real := (selected_spec s A h).2 ⟨r,j.restrict⟩ ⟨least,occ⟩
  let _ := MulAction.compHom T q
  obtain ⟨x,full,ho,W,nz,fix,dim,sm,irr,gen,bij,printed,orb⟩ := real
  refine ⟨x,full,ho,W,nz,fix,dim,sm,irr,?_,bij,printed,orb⟩
  intro ζ
  obtain ⟨hz,act⟩ := gen (e.symm ζ)
  refine ⟨hz,fun w => ?_⟩
  have a := act w
  change W.toRepresentation ⟨_,hz⟩ w = ((e (e.symm ζ)).val : κ) • w at a
  rwa [e.apply_symm_apply] at a

theorem selected_at_depth (law : DepthLaw D.K q A.representation)
    (j : At D.K q (coverDepth D.K q A.representation))
    (occ : Present (K := D.K) j A.representation) :
    GenuineOrbit e D.K A.representation j (selected s A h) :=
  selected_orbit e s A h j law.1 occ

end CuspidalInduction.Cover
