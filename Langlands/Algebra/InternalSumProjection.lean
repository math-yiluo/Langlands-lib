import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projections of an internal direct sum of submodules

For an internal direct sum `M = ⨁ i, N i` of submodules, the projection of `M` onto `N i`
along the other summands, as an endomorphism of `M`. It commutes with every endomorphism of `M`
that maps each `N j` into itself, and a submodule `X` mapped into itself by every projection
is the sum of its intersections `X ⊓ N i`; over a division ring its dimension is the sum of
their dimensions.
-/

noncomputable section

namespace Langlands.InternalSum

open DirectSum

section Ring

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [DecidableEq ι] {N : ι → Submodule R M}

/-- The projection of `M` onto the summand `N i` along the other summands of an internal direct
sum, as an endomorphism of `M`. -/
def projection (h : DirectSum.IsInternal N) (i : ι) : M →ₗ[R] M :=
  (N i).subtype ∘ₗ (DirectSum.component R ι (fun i => N i) i) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h).symm.toLinearMap

theorem projection_mem (h : DirectSum.IsInternal N) (i : ι) (x : M) :
    projection h i x ∈ N i :=
  ((DirectSum.component R ι (fun i => N i) i)
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h).symm x)).2

theorem projection_of_mem (h : DirectSum.IsInternal N) {i : ι} {x : M} (hx : x ∈ N i) :
    projection h i x = x := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h).symm x i : N i) : M) = x
  rw [h.ofBijective_coeLinearMap_of_mem hx]

theorem projection_of_mem_ne (h : DirectSum.IsInternal N) {i j : ι} (hij : i ≠ j) {x : M}
    (hx : x ∈ N i) : projection h j x = 0 := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h).symm x j : N j) : M) = 0
  rw [h.ofBijective_coeLinearMap_of_mem_ne hij hx]
  rfl

/-- The projection of a finite sum of elements of the summands picks out the component. -/
theorem projection_finsupp_sum (h : DirectSum.IsInternal N) (m : ι →₀ M)
    (hm : ∀ i, m i ∈ N i) (j : ι) :
    projection h j (m.sum fun _ x => x) = m j := by
  rw [Finsupp.sum, map_sum]
  rw [Finset.sum_eq_single j]
  · exact projection_of_mem h (hm j)
  · intro i _ hij
    exact projection_of_mem_ne h hij (hm i)
  · intro hj
    rw [Finsupp.notMem_support_iff.mp hj, map_zero]

/-- Every element is the sum of its projections over a finite set of indices. -/
theorem exists_finset_sum_projection (h : DirectSum.IsInternal N) (x : M) :
    ∃ s : Finset ι, ∑ i ∈ s, projection h i x = x := by
  have hx : x ∈ iSup N := by
    rw [h.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨m, hm, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp N x).mp hx
  refine ⟨m.support, ?_⟩
  rw [Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => projection_finsupp_sum h m hm i

/-- The projections commute with every endomorphism that maps each summand into itself. -/
theorem projection_comm (h : DirectSum.IsInternal N) (T : M →ₗ[R] M)
    (hT : ∀ i, ∀ x ∈ N i, T x ∈ N i) (i : ι) (x : M) :
    projection h i (T x) = T (projection h i x) := by
  have hx : x ∈ iSup N := by
    rw [h.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨m, hm, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp N x).mp hx
  have hTm : T (m.sum fun _ x => x) =
      (m.mapRange T (map_zero T)).sum fun _ x => x := by
    rw [Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum, Finsupp.sum, map_sum]
  rw [hTm, projection_finsupp_sum h _ (fun j => by
      rw [Finsupp.mapRange_apply]
      exact hT j _ (hm j)),
    projection_finsupp_sum h m hm, Finsupp.mapRange_apply]

/-- A submodule mapped into itself by every projection is the sum of its intersections with the
summands. -/
theorem eq_iSup_inf_of_map_projection_le (h : DirectSum.IsInternal N) (X : Submodule R M)
    (hX : ∀ i, X.map (projection h i) ≤ X) : X = ⨆ i, X ⊓ N i := by
  refine le_antisymm (fun x hxX => ?_) (iSup_le fun i => inf_le_left)
  obtain ⟨s, hs⟩ := exists_finset_sum_projection h x
  rw [← hs]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.mem_iSup_of_mem i ⟨hX i ⟨x, hxX, rfl⟩, projection_mem h i x⟩

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K] {M : Type*} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {ι : Type*} [DecidableEq ι]

/-- The dimension of the sum of a finite independent family of subspaces is the sum of their
dimensions. -/
theorem finrank_biSup_eq_sum {N : ι → Submodule K M} (hN : iSupIndep N) (s : Finset ι) :
    Module.finrank K (⨆ i ∈ s, N i : Submodule K M) = ∑ i ∈ s, Module.finrank K (N i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (N a) (⨆ i ∈ (s : Set ι), N i) := hN.disjoint_biSup ha
    have hsup : (⨆ i ∈ insert a s, N i) = N a ⊔ ⨆ i ∈ s, N i := by
      rw [Finset.iSup_insert]
    rw [hsup, Finset.sum_insert ha, ← ih]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (N a) (⨆ i ∈ s, N i)
    have hinf : N a ⊓ (⨆ i ∈ s, N i) = ⊥ := by
      have := hdisj.eq_bot
      simpa using this
    rw [hinf, finrank_bot, add_zero] at h
    exact h

/-- The dimension of a subspace mapped into itself by every projection of an internal direct
sum is the sum of the dimensions of its intersections with the summands, over any finite set
of indices outside which the summands vanish. -/
theorem finrank_eq_sum_inf {N : ι → Submodule K M} (h : DirectSum.IsInternal N)
    (X : Submodule K M) (hX : ∀ i, X.map (projection h i) ≤ X) (s : Finset ι)
    (hs : ∀ i ∉ s, N i = ⊥) :
    Module.finrank K X = ∑ i ∈ s, Module.finrank K (X ⊓ N i : Submodule K M) := by
  have hXs : X = ⨆ i ∈ s, X ⊓ N i := by
    refine le_antisymm ?_ (iSup₂_le fun i _ => inf_le_left)
    conv_lhs => rw [eq_iSup_inf_of_map_projection_le h X hX]
    refine iSup_le fun i => ?_
    by_cases hi : i ∈ s
    · exact le_biSup (fun i => X ⊓ N i) hi
    · rw [hs i hi, inf_bot_eq]
      exact bot_le
  have hind : iSupIndep fun i => X ⊓ N i :=
    h.submodule_iSupIndep.mono fun i => inf_le_right
  conv_lhs => rw [hXs]
  exact finrank_biSup_eq_sum hind s

end DivisionRing

end Langlands.InternalSum
