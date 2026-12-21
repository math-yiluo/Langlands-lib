import Langlands.Endoscopy.Weighted.LeviCutInterval
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Real directions and joins of invariant Levi cuts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Intersections of invariant cuts are invariant cuts. One separating cut
for each omitted root suffices. -/
theorem of_separates (hs : ∀ i ∉ S, ∃ T, InvariantCut σ T ∧ S ⊆ T ∧ i ∉ T) :
    InvariantCut σ S := by
  classical
  have aux (s : Finset D.I) (h : ∀ i ∈ s, i ∉ S) :
      ∃ T, InvariantCut σ T ∧ S ⊆ T ∧ ∀ i ∈ s, i ∉ T := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, univ σ, Set.subset_univ _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨U, hu, hsu, hi⟩ := hs i (h i (Finset.mem_insert_self _ _))
      obtain ⟨T, ht, hst, he⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine ⟨_, hu.inter ht, Set.subset_inter hsu hst, fun j hj hj' => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi hj'.1
      · exact he _ hj hj'.2
  obtain ⟨T, ht, hst, he⟩ := aux (Set.toFinite Sᶜ).toFinset (by simp)
  have hts : T ⊆ S := by
    intro i hi
    by_contra hn
    exact he i (by simpa using hn) hi
  exact (Set.Subset.antisymm hts hst) ▸ ht

/-- The range on the character lattice is a finitely generated torsion-free
abelian group. Its integral dual suffices to distinguish every nonzero value. -/
theorem of_linear {W : Type*} [AddCommGroup W] [Module.IsTorsionFree ℤ W]
    (f : D.X →ₗ[ℤ] W) (hf : ∀ g x, f ((σ g).weightEquiv x) = f x) :
    InvariantCut σ {i | f (D.datum.root i) = 0} := by
  apply of_separates
  intro i hi
  have hn : f.rangeRestrict (D.datum.root i) ≠ 0 := fun he => hi (congrArg Subtype.val he)
  let : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  let : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℤ hn
  let z := g.comp f.rangeRestrict
  refine ⟨{j | z (D.datum.root j) = 0}, ⟨z, fun a x => ?_, fun _ => Iff.rfl⟩, ?_, hg⟩
  · exact congrArg g (Subtype.ext (hf a x))
  · intro j hj
    have he : f.rangeRestrict (D.datum.root j) = 0 := Subtype.ext hj
    exact (congrArg g he).trans (map_zero g)

/-- Real fixed directions define exactly the same root sets as integral cuts. -/
theorem of_fixed (e : V ≃ₗ[ℝ] RealCocharacters D) {v : V} (hv : v ∈ fixedFlat e σ ∅) :
    InvariantCut σ {i | e v (ratMap D.X (D.datum.root i)) = 0} :=
  of_linear (((e v).restrictScalars ℤ).comp (ratMap D.X)) fun g x => hv.2 g (ratMap D.X x)

/-- The closure of a set of roots under the defining equations of invariant cuts. -/
def closure (σ : Γ →* D.datum.Aut) (S : Set D.I) : Set D.I :=
  {i | ∀ T, InvariantCut σ T → S ⊆ T → i ∈ T}

theorem closure_cut (σ : Γ →* D.datum.Aut) (S : Set D.I) : InvariantCut σ (closure σ S) := by
  apply of_separates
  intro i hi
  unfold closure at hi
  simp only [Set.mem_ofPred_eq, not_forall] at hi
  obtain ⟨T, hT, hST, hi⟩ := hi
  exact ⟨T, hT, fun _ hj => hj T hT hST, hi⟩

theorem subset_closure (σ : Γ →* D.datum.Aut) (S : Set D.I) : S ⊆ closure σ S :=
  fun _ hi _ _ h => h hi

theorem flat_closure (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut) (S : Set D.I) :
    fixedFlat e σ (closure σ S) = fixedFlat e σ S := by
  apply le_antisymm (((closure_cut σ S).flat_le_iff e).mpr (subset_closure σ S))
  intro v hv
  have h0 : v ∈ fixedFlat e σ ∅ := ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩
  refine ⟨?_, hv.2⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hi _ (of_fixed e h0) (fun j hj => hv.1 _ ⟨j, hj, rfl⟩)

variable {h : InvariantCut σ M}

instance : SemilatticeSup h.Interval where
  sup A B := ⟨closure σ (A.roots ∪ B.roots),
    A.contains.trans (Set.subset_union_left.trans (subset_closure _ _)), closure_cut _ _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (subset_closure _ _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_closure _ _)
  sup_le A B C ha hb := show closure σ (A.roots ∪ B.roots) ⊆ C.roots from
    fun _ hi => hi _ C.cut (Set.union_subset ha hb)

/-- The join condition for successive Levi descent in the fixed metric. -/
theorem flat_sup (h : InvariantCut σ M) (e : V ≃ₗ[ℝ] RealCocharacters D) (A B : h.Interval) :
    (h.spaces e).flat (A ⊔ B) = (h.spaces e).flat A ⊓ (h.spaces e).flat B := by
  refine le_antisymm (le_inf ((h.spaces e).antitone le_sup_left)
    ((h.spaces e).antitone le_sup_right)) ?_
  change _ ≤ fixedFlat e σ (closure σ (A.roots ∪ B.roots))
  rw [flat_closure]
  intro v hv
  refine ⟨?_, hv.1.2⟩
  rintro _ ⟨i, hi|hi, rfl⟩
  · exact hv.1.1 _ ⟨i, hi, rfl⟩
  · exact hv.2.1 _ ⟨i, hi, rfl⟩

end Langlands.Endoscopy.Weighted.InvariantCut
