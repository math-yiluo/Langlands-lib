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

variable [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup E] [T2Space E]
    [TopologicalSpace T] [MulAction G T] [Nonempty T]
    {χ : q.ker →* κˣ} (D : DepthGeometry G T)

open Langlands.Cohomology

theorem union_minimum (ext : Extension q) (sm : IsSmooth π)
    (irr : π.IsIrreducible) (gen : Genuine χ π) {p : ℕ} (hp : (p : κ) ≠ 0)
    (pro : ∀ x s, IsProPSubgroup p (D.K x s))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    {I : Type*} (chart : I → T)
    (pair : ∀ x y : T, ∃ (g : G) (a b : I), x = g • chart a ∧ y = g • chart b)
    (generated : ∀ s, GeneratedOn (fun x => D.K x s) chart) :
    DepthLaw D.K q π := by
  obtain ⟨least,uniq,_⟩ := splitting_depth D ext sm irr gen hp pro hB localLift chart pair generated
  constructor
  · unfold coverDepth
    rwa [levels_eq]
  intro r j l hj hl
  exact (sections q (fun x => D.K x r)).symm.injective (uniq r j.restrict l.restrict hj hl)

end CuspidalInduction.Cover
