import Langlands.Endoscopy.TwistedGL.Example343Statement

/-! # The two refinements and Weyl elements in the GL₄ example -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear

namespace Example343

private theorem matching : strings.Matches Fin.revPerm := by
  constructor
  · exact BlockShape.ext_of_size rfl (by decide +kernel)
  intro i a
  change strings.width i.rev.rev (-a) = strings.width i a
  rw [Fin.rev_rev]
  unfold Strings.width
  refine Finset.sum_equiv (Equiv.sigmaCongrRight (fun _ => Fin.revPerm)) ?_ (fun _ _ => rfl)
  rintro ⟨j, k⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (strings.degree i j : ℤ) - 1 - 2 * k.val = -a ↔
    (strings.degree i j : ℤ) - 1 - 2 * k.rev.val = a
  rw [Fin.val_rev]
  omega

private def entry (i : Fin shape.length) (j : Fin (strings.support i).card) : ℤ :=
  (shape.size i : ℤ) - 1 - 2 * j.val

private theorem level (i : Fin shape.length) (j : Fin (strings.support i).card) :
    (strings.levels i j).val = entry i j := by
  have hmem : ∀ i j, entry i j ∈ strings.support i := by decide +kernel
  have h : (fun k => entry i k.rev) = (strings.support i).orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl (fun k => hmem i k.rev)
    intro k l hkl
    simp only [entry, Fin.val_rev]
    omega
  change (strings.support i).orderEmbOfFin rfl j.rev = _
  rw [← h]
  exact congrArg (entry i) (Fin.rev_rev j)

private theorem first_shape : strings.first = BlockShape.singletons 4 := by
  have hw : ∀ i j, strings.width i (entry i j) = 1 := by decide +kernel
  refine BlockShape.ext_of_size rfl fun k => ?_
  let p := strings.label k
  exact (congrArg (strings.width p.1) (level p.1 p.2)).trans (hw p.1 p.2)

private theorem second_shape : strings.second = BlockShape.singletons 4 := by
  refine BlockShape.ext_of_size rfl fun k => ?_
  change strings.first.size (strings.secondOrder k) = 1
  have h : ∀ i, strings.first.size i = 1 := by
    rw [first_shape]
    exact fun _ => rfl
  apply h

private theorem first_weights :
    (fun i : Fin 4 => strings.exponent i) = ![2, 0, -2, 0] := by
  trans fun i : Fin 4 => entry (strings.label i).1 (strings.label i).2
  · exact funext fun i => level (strings.label i).1 (strings.label i).2
  · decide +kernel

private theorem reverse_slots : strings.reversal = Equiv.swap (0 : Fin 4) 2 := by
  have h : ∀ i : Fin 4, (strings.reversal i).val = (Equiv.swap (0 : Fin 4) 2 i).val := by
    decide +kernel
  exact Equiv.ext fun i => Fin.ext (h i)

private theorem sort_slots : strings.secondOrder = Equiv.swap (2 : Fin 4) 3 := by
  change Tuple.sort (fun i : Fin 4 => -strings.exponent i) = _
  simp only [first_weights]
  symm
  apply Tuple.eq_sort_iff.mpr
  unfold Monotone
  decide +kernel

private theorem coordinates :
    strings.first.blockPermutation = (BlockShape.singletons 4).blockPermutation := by
  have h : HEq strings.first.blockPermutation (BlockShape.singletons 4).blockPermutation := by
    rw [first_shape]
  exact eq_of_heq h

private theorem internal : strings.w₁ = Equiv.swap 0 2 := by
  unfold Strings.w₁
  rw [reverse_slots, coordinates]
  decide +kernel

private theorem reorder : strings.w₂ = Equiv.swap 2 3 := by
  unfold Strings.w₂
  rw [sort_slots, coordinates]
  decide +kernel

private theorem top : strings.wPrime Fin.revPerm = Equiv.swap 1 2 := by
  unfold Strings.wPrime
  rw [reorder]
  decide +kernel

end Example343

open Example343

/-- The two orderings, the twisted weights and the permutation diagram of
AGIKMS Example 3.4.3. -/
theorem example343 : Example343Statement := by
  refine ⟨matching, first_shape, second_shape, ?_, internal, reorder, ?_, ?_, ?_, top, ?_⟩
  · refine ⟨OrderIso.refl (Fin 4), first_weights, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [sort_slots, reverse_slots, first_weights]
      decide +kernel
  · rw [internal]
    decide +kernel
  · rw [reorder]
    decide +kernel
  · decide +kernel
  · rw [internal, reorder, top]
    decide +kernel

end Langlands.Endoscopy.TwistedGL
