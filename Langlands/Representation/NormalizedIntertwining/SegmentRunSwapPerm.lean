import Langlands.Representation.NormalizedIntertwining.SegmentRunInvariant

/-!
# The member permutation of a permutation of items

If the items of `A'` are those of `A` permuted by `σ`, the refined permutation of the flattened
arrangement `A` (outer blocks moved by `σ`, inner order kept) is, in segment positions,
`arrPerm A' * (arrPerm A)⁻¹`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

section Flatten

variable {N : ℕ}

/-- Flattened indices of equal refined shapes agree. -/
theorem flattenBlockEquiv_val_eq {B B' : BlockShape N} (h : B = B') {S : BlockRefinement B}
    {S' : BlockRefinement B'} (hS : HEq S S') (i : Fin B.length) (a : Fin (S i).length)
    (i' : Fin B'.length) (a' : Fin (S' i').length) (hi : (i : ℕ) = i') (ha : (a : ℕ) = a') :
    ((B.flattenBlockEquiv S ⟨i, a⟩ : Fin _) : ℕ) = (B'.flattenBlockEquiv S' ⟨i', a'⟩ : ℕ) := by
  subst h
  cases hS
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : a = a' := Fin.ext ha
  rfl

end Flatten

section Members

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A A' : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A) (hA' : IsArrangement k A')

theorem arrPosition_flattenBlockEquiv
    (q : Σ g : Fin (arrShape n hA).length, Fin (arrRefinement n hA g).length) :
    arrPosition n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) q) =
      memberEquiv hA q :=
  congrArg (memberEquiv hA) (Equiv.symm_apply_apply _ q)

theorem memberEquiv_eq_of_get (i' : Fin A'.length) (i : Fin A.length) (hi : A'[i'] = A[i])
    (a' : Fin (itemLen A'[i'])) (a : Fin (itemLen A[i])) (ha : (a' : ℕ) = a) :
    memberEquiv hA' ⟨i', a'⟩ = memberEquiv hA ⟨i, a⟩ := by
  have h1 : (memberMap A' ⟨i', a'⟩) = memberMap A ⟨i, a⟩ := by
    simp only [memberMap, hi, ha]
  have h2 : (memberEquiv hA' ⟨i', a'⟩).1 = (memberEquiv hA ⟨i, a⟩).1 := congrArg Prod.fst h1
  refine Sigma.ext h2 ?_
  refine (Fin.heq_ext_iff (by rw [h2])).mpr ?_
  exact congrArg Prod.snd h1

theorem arrPerm_apply_arrPosition
    (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    arrPerm n hA (segmentPosition k (arrPosition n hA q)) =
      Fin.cast (flatten_arrShape_length n hA) q := by
  have h := arrPerm_spec n hA q
  rw [Equiv.symm_apply_eq] at h
  rw [← h]
  exact (arrPerm n hA).apply_symm_apply _

variable (σ : Equiv.Perm (Fin A.length)) (hl : A'.length = A.length)
  (hget : ∀ i : Fin A'.length, A'[i] = A[σ⁻¹ (Fin.cast hl i)])

include hget in
/-- The refined permutation of the flattened arrangement, in segment positions. -/
theorem refinedPermutation_arr_heq :
    HEq (refinedPermutation (arrShape n hA) (arrRefinement n hA) σ)
      (arrPerm n hA' * (arrPerm n hA)⁻¹) := by
  refine perm_heq_of_length (flatten_arrShape_length n hA) _ _ fun q => ?_
  obtain ⟨⟨g, a⟩, rfl⟩ := ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).surjective q
  obtain ⟨j, rfl⟩ : ∃ j, g = σ⁻¹ j := ⟨σ g, by simp⟩
  have hL := refinedPermutation_apply_val (arrShape n hA) (arrRefinement n hA) σ j a
  rw [hL]
  let i' : Fin A'.length := Fin.cast hl.symm j
  have hi : A'[i'] = A[σ⁻¹ j] := by
    have := hget i'
    simpa [i'] using this
  let a' : Fin (arrRefinement n hA' i').length :=
    ⟨a, by
      have h1 : (a : ℕ) < itemLen A[σ⁻¹ j] := a.2
      change (a : ℕ) < itemLen A'[i']
      rw [hi]
      exact h1⟩
  have hmem : memberEquiv hA' ⟨i', a'⟩ = memberEquiv hA ⟨σ⁻¹ j, a⟩ :=
    memberEquiv_eq_of_get hA hA' i' (σ⁻¹ j) hi a' a rfl
  have hpos : arrPosition n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨σ⁻¹ j, a⟩) =
      arrPosition n hA' ((arrShape n hA').flattenBlockEquiv (arrRefinement n hA') ⟨i', a'⟩) := by
    rw [arrPosition_flattenBlockEquiv, arrPosition_flattenBlockEquiv]
    exact hmem.symm
  have hspec := arrPerm_spec n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨σ⁻¹ j, a⟩)
  rw [Equiv.symm_apply_eq] at hspec
  rw [Equiv.Perm.mul_apply, hspec, hpos, arrPerm_apply_arrPosition]
  exact flattenBlockEquiv_val_eq (arrShape_eq_permuted σ hl hget n k hA hA').symm
    (itemwise_heq σ hl hget (itemShape n)).symm j a i' a' (by simp [i']) rfl

end Members

section Canonical

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A A' : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A) (hA' : IsArrangement k A')
  (w₁ : Equiv.Perm (Fin (segmentShape n k).length))

/-- The permutation of the datum `w₁ (δ, λ)` that puts the arrangement `A` in place. -/
def arrY : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) :=
  (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA) * w₁⁻¹

theorem arrY_mul : (show Equiv.Perm (Fin (segmentShape n k).length) from arrY n hA w₁) * w₁ =
    (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA) := by
  change (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA) * w₁⁻¹ * w₁ = _
  rw [inv_mul_cancel_right]

theorem arrY_spec (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    (segmentPosition k).symm
      (((show Equiv.Perm (Fin (segmentShape n k).length) from arrY n hA w₁) * w₁)⁻¹
        (Fin.cast (flatten_arrShape_length n hA) q)) = arrPosition n hA q := by
  rw [arrY_mul]
  exact arrPerm_spec n hA q

theorem arrY_move :
    (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
        arrPerm n hA' * (arrPerm n hA)⁻¹) * arrY n hA w₁ = arrY n hA' w₁ := by
  change (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA') *
      (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA)⁻¹ *
      ((show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA) * w₁⁻¹) =
    (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA') * w₁⁻¹
  refine Equiv.ext fun x => ?_
  change arrPerm n hA' ((arrPerm n hA)⁻¹ (arrPerm n hA (w₁⁻¹ x))) = arrPerm n hA' (w₁⁻¹ x)
  exact congrArg (arrPerm n hA') ((arrPerm n hA).symm_apply_apply _)

end Canonical


end Langlands.NormalizedIntertwining
