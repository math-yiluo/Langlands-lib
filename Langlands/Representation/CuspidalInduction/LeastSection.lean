import Langlands.Representation.CuspidalInduction.SplittingDepth
import Langlands.Representation.CuspidalInduction.Occurrence

/-! The first splitting is unique and invariant under isomorphism. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology
open scoped NNReal
variable {κ G E T V W A : Type*} [Field κ] [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [TopologicalSpace T] [MulAction G T]
    [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
    (D : DepthGeometry G T) {q : E →* G} {χ : q.ker →* κˣ}
    {π : Representation κ E V} {σ : Representation κ E W}

abbrev Splittings (q : E →* G) :=
  Σ r : ℝ≥0, SectionAt q (fun x => D.K x r)

def Occurring (π : Representation κ E V) (i : Splittings D q) : Prop :=
  IsLeast (splittingLevels D q π) i.1 ∧ Appears i.2 π

theorem transport_occurring {i : Splittings D q} (hi : Occurring D π i)
    (e : π.Equiv σ) : Occurring D σ i := by
  have eq : splittingLevels D q π = splittingLevels D q σ := by
    ext r
    exact ⟨fun ⟨j,hj⟩ => ⟨j,hj.equiv e⟩,fun ⟨j,hj⟩ => ⟨j,hj.equiv e.symm⟩⟩
  exact ⟨eq ▸ hi.1,hi.2.equiv e⟩

theorem unique_start [Nonempty T] [IsTopologicalGroup G] [T2Space G]
    [IsTopologicalGroup E] [T2Space E] {p : ℕ}
    (ext : Extension q) (smooth : IsSmooth π) (irr : π.IsIrreducible)
    (gen : Genuine χ π) (hp : (p : κ) ≠ 0)
    (pro : ∀ x s, IsProPSubgroup p (D.K x s))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (chart : A → T) (pair : ∀ x y : T, ∃ (g : G) (a b : A),
      x = g • chart a ∧ y = g • chart b)
    (generated : ∀ s, GeneratedOn (fun x => D.K x s) chart) :
    ∃! i : Splittings D q, Occurring D π i := by
  obtain ⟨m,un,j,hj,_⟩ :=
    splitting_depth D ext smooth irr gen hp pro hB localLift chart pair generated
  refine ⟨⟨_,j⟩,⟨m,hj⟩,?_⟩
  rintro ⟨s,k⟩ ⟨ms,hk⟩
  have es : s = sInf (splittingLevels D q π) := ms.unique m
  subst s
  exact congrArg (Sigma.mk _) (un _ k j hk hj)

end CuspidalInduction.Cover
