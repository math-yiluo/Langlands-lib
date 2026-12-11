import Langlands.Representation.Archimedean.AlternatingCornerIdentity
import Langlands.Algebra.StandardPolynomial

/-! # The rank bound detected by the interleaved polynomial -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "R" => E →L[ℂ] E

/-- If all interleaved alternations in degree `D² + 1` vanish in the corner
`P × P†`, then the range of `P` has dimension at most `D`. -/
theorem finrank_range_le_of_interleavedAlternation_eq_zero (P : R) (D : ℕ)
    (h : ∀ X Y : Fin (D * D + 1) → R,
      interleavedAlternation (fun i => P * Y i * P.adjoint) (fun i => P * X i * P.adjoint) = 0) :
    FiniteDimensional ℂ P.toLinearMap.range ∧ Module.finrank ℂ P.toLinearMap.range ≤ D := by
  classical
  have := (finiteDimensional_range_of_interleavedAlternation_eq_zero P D h).1
  refine ⟨inferInstance, ?_⟩
  let W := P.toLinearMap.range
  let m := Module.finrank ℂ W
  let r := D * D + 1
  change m ≤ D
  by_contra! hlt
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin m × Fin m) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    dsimp [r]
    nlinarith [Nat.mul_le_mul hlt hlt]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (i : Fin r) : Fin m := (e i).1
  let b (i : Fin r) : Fin m := (e i).2
  let first : Fin r := ⟨0, Nat.zero_lt_succ _⟩
  let atIndex (i : ℕ) : Fin r := if hi : i < r then ⟨i, hi⟩ else first
  have atIndex_val (i : Fin r) : atIndex i.val = i := dite_eq_left i.isLt
  have atIndex_end : atIndex r = first := dite_eq_right (Nat.lt_irrefl _)
  let basis : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let v (i : Fin m) : E := (basis i : W).val
  have hv (i j : Fin m) : inner ℂ (v i) (v j) = if i = j then 1 else 0 := by
    rw [← Submodule.coe_inner]
    exact basis.inner_eq_ite i j
  obtain ⟨s, hs⟩ := P.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    P.toLinearMap.range_rangeRestrict
  let u (i : Fin m) : E := s (basis i)
  have hu (i : Fin m) : P (u i) = v i :=
    congrArg Subtype.val (LinearMap.congr_fun hs (basis i))
  let M (i j : Fin m) : R := (innerSL ℂ (v j)).smulRight (v i)
  let L (i j : Fin m) : R := (innerSL ℂ (u j)).smulRight (u i)
  have hL (i j : Fin m) : P * L i j * P.adjoint = M i j := by
    ext z
    simp only [L, M, mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul, hu, ContinuousLinearMap.adjoint_inner_right]
  have hM (i j k l : Fin m) : M i j * M k l = if j = k then M i l else 0 := by
    ext z
    simp only [M, mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, hv]
    split_ifs <;> simp
  have hMv (i j : Fin m) : M i j (v j) = v i := by
    simp only [M, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hv, ite_true, one_smul]
  let X (i : Fin r) : R := L (a i) (b i)
  let Y (i : Fin r) : R := L (b i) (a (atIndex (i.val + 1)))
  have hz := h X Y
  simp only [X, Y, hL, interleavedAlternation_apply] at hz
  have hfactor (i j : Fin r) : M (a i) (b i) * M (b j) (a (atIndex (j.val + 1))) =
      if b i = b j then M (a i) (a (atIndex (j.val + 1))) else 0 := hM _ _ _ _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))] at hz
  · simp only [Equiv.Perm.coe_one, id_eq, hfactor, ite_true, map_one, one_smul] at hz
    let f (i : ℕ) := M (a (atIndex i)) (a (atIndex (i + 1)))
    have he : (List.ofFn fun i : Fin r => M (a i) (a (atIndex (i.val + 1)))) =
        (List.range' 0 r).map f := by
      rw [← List.range_eq_range', ← Langlands.Algebra.ofFn_eq_map_range]
      simp only [f, atIndex_val]
    have hpath (k l : ℕ) (hl : l + k = r) :
        ((List.range' l k).map f).prod (v (a first)) = v (a (atIndex l)) := by
      induction k generalizing l with
      | zero =>
        have hr : l = r := by omega
        simp [hr, atIndex_end]
      | succ k ih =>
        rw [List.range'_succ, List.map_cons, List.prod_cons, mul_apply_eq_comp, ih (l + 1) (by omega)]
        exact hMv _ _
    rw [he] at hz
    have hv0 := hpath r 0 (Nat.zero_add _)
    rw [hz, zero_apply] at hv0
    exact (basis.orthonormal.ne_zero (a (atIndex 0))) (Subtype.ext hv0.symm)
  · intro σ _ hσ
    have hm : ∃ i : Fin r, i ≠ first ∧ σ i ≠ i := by
      by_contra! hfix
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      by_cases hi : i = first
      · subst i
        by_contra hn
        exact hn (σ.injective (hfix (σ first) hn))
      · exact hfix i hi
    obtain ⟨i, hi, hσi⟩ := hm
    let factors := List.ofFn fun j : Fin r =>
      M (a (σ j)) (b (σ j)) * M (b j) (a (atIndex (j.val + 1)))
    suffices hzero : factors.prod = 0 by
      change Equiv.Perm.sign σ • factors.prod = 0
      rw [hzero, smul_zero]
    by_cases hb : b (σ i) = b i
    · have ha : a (σ i) ≠ a i := fun ha => hσi (e.injective (Prod.ext ha hb))
      have hi0 : 0 < i.val := by
        by_contra! hi0
        exact hi (Fin.ext (Nat.eq_zero_of_le_zero hi0))
      let j : ℕ := i.val - 1
      have hj : j + 1 = i.val := Nat.sub_add_cancel hi0
      have hnext : j + 1 < factors.length := by
        dsimp only [factors]
        rw [List.length_ofFn, hj]
        exact i.isLt
      have hj' : j < r := by omega
      apply Langlands.Algebra.list_prod_eq_zero_of_adjacent factors j hnext
      simp only [factors, List.getElem_ofFn, hfactor]
      have hji : (⟨j + 1, by omega⟩ : Fin r) = i := Fin.ext hj
      change
        (if b (σ ⟨j, hj'⟩) = b ⟨j, hj'⟩ then M (a (σ ⟨j, hj'⟩)) (a (atIndex (j + 1))) else 0) *
        (if b (σ ⟨j + 1, by omega⟩) = b ⟨j + 1, by omega⟩ then
          M (a (σ ⟨j + 1, by omega⟩)) (a (atIndex (j + 1 + 1))) else 0) = 0
      rw [hji, hj, atIndex_val, ite_eq_left hb]
      split_ifs with hprev
      · rw [hM, ite_eq_right ha.symm]
      · rw [zero_mul]
    · apply List.prod_eq_zero
      exact (List.mem_ofFn' _ _).mpr ⟨i, by simp [hfactor, hb]⟩
  · simp

end Langlands.Archimedean
