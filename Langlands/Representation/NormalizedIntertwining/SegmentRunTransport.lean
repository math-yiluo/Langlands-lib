import Langlands.Representation.NormalizedIntertwining.SegmentRunBlocks

/-!
# Arrangements related by a permutation of their items

If the items of `A'` are those of `A` permuted by `σ` (`A'[i] = A[σ⁻¹ i]`), every datum of `A'`
built item by item is the `σ`-permuted datum of `A`: the coarse shapes are equal and the
refinements, blocks, offsets, rational families and centres agree up to that equality. The
adjacent swap of two items is the basic instance.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section General

variable {m : ℕ}

theorem heq_app_of_eq {α : Sort*} {β : α → Sort*} (G : ∀ x, β x) {a b : α} (h : a = b) :
    HEq (G a) (G b) := by
  subst h
  rfl

variable {A A' : List (Fin m × ℕ × ℕ)} (σ : Equiv.Perm (Fin A.length))
  (hl : A'.length = A.length) (hget : ∀ i : Fin A'.length, A'[i] = A[σ⁻¹ (Fin.cast hl i)])

include hget in
/-- Item-wise data of `A'` are the `σ`-permuted item-wise data of `A`. -/
theorem itemwise_heq {β : (Fin m × ℕ × ℕ) → Sort*} (G : ∀ x, β x) :
    HEq (fun i : Fin A'.length => G A'[i]) (fun i : Fin A.length => G A[σ⁻¹ i]) := by
  refine Function.hfunext (congrArg Fin hl) fun i j hij => ?_
  have hj : j = Fin.cast hl i := by
    have := (Fin.heq_ext_iff hl).mp hij
    exact Fin.ext this.symm
  subst hj
  exact heq_app_of_eq G (hget i)

variable (n k : Fin m → ℕ) (hA : IsArrangement k A) (hA' : IsArrangement k A')

include hget in
theorem arrShape_eq_permuted : arrShape n hA' = permutedShape (arrShape n hA) σ := by
  refine BlockShape.ext_of_size hl fun i => ?_
  change itemLen A'[i] * (n (A'[i]).1 + 1) = itemLen A[σ⁻¹ (Fin.cast hl i)] * (n (A[σ⁻¹ (Fin.cast hl i)]).1 + 1)
  rw [hget i]

end General

section Target

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A)

/-- Reversing the members of an item does not change its (uniform) shape. -/
theorem permutedShape_itemShape (x : Fin m × ℕ × ℕ) :
    permutedShape (itemShape n x) Fin.revPerm = itemShape n x :=
  BlockShape.ext_of_size rfl fun _ => rfl

/-- The refinement of the reversed items is the refinement of the items. -/
theorem arrTargetRefinement_eq : arrTargetRefinement n hA = arrRefinement n hA :=
  funext fun g => permutedShape_itemShape n A[g]

theorem flattened_heq_of_refinement_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) {S S' : BlockRefinement B} (hS : S = S')
    {δ : ∀ g, Blocks.{uF, uV} T (S g)} {δ' : ∀ g, Blocks.{uF, uV} T (S' g)} (hδ : HEq δ δ') :
    HEq (Parabolic.flattenedSmoothFamily F T B S δ) (Parabolic.flattenedSmoothFamily F T B S' δ') := by
  subst hS
  cases hδ
  rfl

theorem flatParameter_heq_of_refinement_eq {N : ℕ} (B : BlockShape N) {S S' : BlockRefinement B}
    (hS : S = S') {v : ∀ g, Fin (S g).length → ℝ} {v' : ∀ g, Fin (S' g).length → ℝ}
    (hv : HEq v v') (μ : Fin B.length → ℂ) :
    HEq (flatParameter B S (shiftedInner B S v μ)) (flatParameter B S' (shiftedInner B S' v' μ)) := by
  subst hS
  cases hv
  rfl

theorem arrTargetBlocks_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData)
    (π : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) :
    HEq (arrTargetBlocks T n k π hA) (arrBlocks T n k π hA) := by
  refine Function.hfunext rfl fun g g' hg => ?_
  obtain rfl := eq_of_heq hg
  exact blocks_heq_of_cast T (permutedShape_itemShape n A[g]) _ _ fun i => HEq.rfl

theorem arrTarget_flattened_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData)
    (π : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) :
    HEq (Parabolic.flattenedSmoothFamily F T (arrShape n hA) (arrTargetRefinement n hA)
        (arrTargetBlocks T n k π hA))
      (Parabolic.flattenedSmoothFamily F T (arrShape n hA) (arrRefinement n hA)
        (arrBlocks T n k π hA)) :=
  flattened_heq_of_refinement_eq T (arrShape n hA) (arrTargetRefinement_eq n hA)
    (arrTargetBlocks_heq n hA T π)

theorem arrTarget_flatParameter_heq (μ : Fin A.length → ℂ) :
    HEq (flatParameter (arrShape n hA) (arrTargetRefinement n hA)
        (shiftedInner (arrShape n hA) (arrTargetRefinement n hA) (arrOffsets n k hA) μ))
      (flatParameter (arrShape n hA) (arrRefinement n hA)
        (shiftedInner (arrShape n hA) (arrRefinement n hA) (arrOffsets n k hA) μ)) :=
  flatParameter_heq_of_refinement_eq (arrShape n hA) (arrTargetRefinement_eq n hA) HEq.rfl μ

end Target

section Swap

variable {m : ℕ} (L R : List (Fin m × ℕ × ℕ)) (x y : Fin m × ℕ × ℕ)

theorem swap_length : (L ++ y :: x :: R).length = (L ++ x :: y :: R).length := by
  simp

/-- The transposition of the two swapped positions. -/
def swapPerm : Equiv.Perm (Fin (L ++ x :: y :: R).length) :=
  Equiv.swap ⟨L.length, by simp⟩ ⟨L.length + 1, by simp⟩

theorem swap_get (i : Fin (L ++ y :: x :: R).length) :
    (L ++ y :: x :: R)[i] =
      (L ++ x :: y :: R)[(swapPerm L R x y)⁻¹ (Fin.cast (swap_length L R x y) i)] := by
  rcases i with ⟨i, hi⟩
  have hlen : (L ++ y :: x :: R).length = L.length + 2 + R.length := by simp; omega
  have hval : (((swapPerm L R x y)⁻¹ (Fin.cast (swap_length L R x y) ⟨i, hi⟩) :
      Fin (L ++ x :: y :: R).length) : ℕ) =
      if i = L.length then L.length + 1 else if i = L.length + 1 then L.length else i := by
    simp only [swapPerm, Equiv.swap_inv, Fin.cast_mk]
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  simp only [Fin.getElem_fin, hval]
  split_ifs with h0 h1
  · subst h0
    simp
  · subst h1
    simp
  · by_cases hL : i < L.length
    · simp [List.getElem_append_left hL]
    · obtain ⟨r, rfl⟩ : ∃ r, i = L.length + 2 + r := ⟨i - L.length - 2, by omega⟩
      simp [List.getElem_append_right, Nat.add_assoc, Nat.add_comm 2 r]

end Swap

end Langlands.NormalizedIntertwining
