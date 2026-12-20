import Langlands.Endoscopy.Tempered.SplitCentralizerStatement
import Langlands.Endoscopy.Tempered.SplitPinnedProof

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u
namespace Principal
variable {F : Type u} [Field F] {b : Family} {n d : ℕ}

private theorem entry [CharZero F] (i j : Index b n) (r : Fin n) :
    negativeSimple b F r i j ≠ 0 ↔
    i.val = j.val + 1 ∧ (j.val = r.val ∨ i.rev.val = r.val) := by
  have hs : (if b = .oddSO ∧ r.val + 1 = n then (2 : F) else 1) ≠ 0 := by
    split <;> norm_num
  rw [negativeSimple, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hs,
    Matrix.transpose_apply, rootVector, Matrix.sub_apply, Matrix.single_apply]
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_rev]
  by_cases hl : b = .sp ∧ r.val + 1 = n
  · rw [ite_eq_left hl, Matrix.zero_apply, sub_zero]
    simp only [Fin.ext_iff, row, nextCol]
    rcases hl with ⟨rfl,hr⟩
    simp only [size] at hi hj ⊢
    split <;> norm_num <;> omega
  · rw [ite_eq_right hl, Matrix.single_apply]
    have diff (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : F) else 0) - (if q then 1 else 0) ≠ 0 ↔ (p ∧ ¬q) ∨ (q ∧ ¬p) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [diff]
    simp only [Fin.ext_iff, Fin.val_rev, row, nextCol]
    cases b <;> simp [size] at hl hi hj ⊢ <;> omega

def Shift (Y : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ i j, Y i j ≠ 0 ↔ i.val = j.val + 1

theorem opposite_shift [CharZero F] (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    Shift (∑ i : Fin n, c i • negativeSimple b F i) := by
  intro i j
  rw [Matrix.sum_apply]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val = j.val + 1
  · have ht : ∃! r : Fin n, j.val = r.val ∨ i.rev.val = r.val := by
      by_cases h' : j.val < n
      · refine ⟨⟨j.val,h'⟩, Or.inl rfl, ?_⟩
        intro r hr
        apply Fin.ext
        change r.val = j.val
        rw [Fin.val_rev] at hr
        cases b <;> simp only [size] at hr hi hj <;> omega
      · have hrev : i.rev.val < n := by
          rw [Fin.val_rev]
          cases b <;> simp only [size] at hi hj ⊢ <;> omega
        refine ⟨⟨i.rev.val,hrev⟩, Or.inr rfl, ?_⟩
        intro r hr
        apply Fin.ext
        change r.val = i.rev.val
        omega
    obtain ⟨r,hr,hu⟩ := ht
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _), iff_true_intro h, iff_true]
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero (hc r) ((entry i j r).mpr ⟨h,hr⟩)
    · intro s _ hs
      have hz : negativeSimple b F s i j = 0 := by
        by_contra hh
        exact hs (hu s ((entry i j s).mp hh).2)
      rw [Matrix.smul_apply, hz, smul_zero]
  · have hz (s : Fin n) : negativeSimple b F s i j = 0 := by
      by_contra hh
      exact h ((entry i j s).mp hh).1
    simp [Matrix.smul_apply, hz, h]

variable {Y : Matrix (Fin d) (Fin d) F}

theorem power (hY : Shift Y) (k : ℕ) (i j : Fin d) :
    (Y ^ k) i j ≠ 0 ↔ i.val = j.val + k := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · intro h
      obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp ht
      rw [ih] at hm
      rw [hY] at hn
      omega
    · intro h
      let t : Fin d := ⟨j.val + 1, by omega⟩
      have ht : t.val = j.val + 1 := rfl
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · exact mul_ne_zero ((ih i t).mpr (by omega)) ((hY t j).mpr ht)
      · intro s _ hs
        have hz : Y s j = 0 := by
          by_contra h'
          exact hs (Fin.ext ((hY s j).mp h'))
        rw [hz, mul_zero]

private theorem nil_index (hY : Shift Y) (k : ℕ) : Y ^ k = 0 ↔ d ≤ k := by
  constructor
  · intro he
    by_contra! hk
    have h := (power hY k ⟨k,hk⟩ ⟨0,by omega⟩).mpr (Nat.zero_add k).symm
    exact h (by rw [he]; rfl)
  · intro hk
    ext i j
    by_contra he
    have ht := (power hY k i j).mp he
    omega

private theorem independent (hY : Shift Y) :
    LinearIndependent F (fun i : Fin d => Y ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hi := i.isLt
  let z : Fin d := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  have h := Matrix.ext_iff.mpr ha i z
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right ((power hY _ _ _).mpr (by omega))
  · intro j _ hj
    have he : (Y ^ j.val) i z = 0 := by
      by_contra hn
      have := (power hY _ _ _).mp hn
      exact hj (Fin.ext (by omega))
    rw [Matrix.smul_apply, he, smul_zero]

theorem commute_poly (hY : Shift Y) (M : Matrix (Fin d) (Fin d) F) (hm : M * Y = Y * M) :
    ∃ a : Fin d → F, M = ∑ i : Fin d, a i • Y ^ i.val := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, by ext i; exact Fin.elim0 i⟩
  let z : Fin d := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  let a (i : Fin d) := M i z / (Y ^ i.val) i z
  let N := ∑ i : Fin d, a i • Y ^ i.val
  have hn : Commute N Y := by
    change N * Y = Y * N
    unfold N
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']
  have hcol (i : Fin d) : M i z = N i z := by
    unfold N
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ _ ((power hY _ _ _).mpr (by omega))).symm
    · intro j _ hj
      have he : (Y ^ j.val) i z = 0 := by
        by_contra h
        have := (power hY _ _ _).mp h
        exact hj (Fin.ext (by omega))
      rw [Matrix.smul_apply, he, smul_zero]
  refine ⟨a, ?_⟩
  change M = N
  ext i j
  have he : (M * Y ^ j.val) i z = (N * Y ^ j.val) i z := by
    rw [((show Commute M Y from hm).pow_right j.val).eq, (hn.pow_right j.val).eq,
      Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [hcol]
  have ht (A : Matrix (Fin d) (Fin d) F) : (A * Y ^ j.val) i z = A i j * (Y ^ j.val) j z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    intro k _ hk
    have he' : (Y ^ j.val) k z = 0 := by
      by_contra h
      have := (power hY _ _ _).mp h
      exact hk (Fin.ext (by omega))
    rw [he', mul_zero]
  rw [ht, ht] at he
  exact mul_right_cancel₀ ((power hY _ _ _).mpr (by omega)) he

private theorem move_power (J : Matrix (Fin d) (Fin d) F) (h : Yᵀ * J + J * Y = 0) (k : ℕ) :
    (Y ^ k)ᵀ * J = J * (-Y) ^ k := by
  have hs : Yᵀ * J = J * -Y := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc,
      ih, Matrix.mul_assoc, pow_succ]

variable {A : Mat b n F}

private theorem span_eq [CharZero F] (hY : Shift A)
    (hs : Aᵀ * gram b n F + gram b n F * A = 0) :
    Submodule.span F (Set.range (fun i : Fin n => A ^ (2 * i.val + 1))) = lieCentralizer A := by
  let S := Submodule.span F (Set.range (fun i : Fin n => A ^ (2 * i.val + 1)))
  have he (k : ℕ) : (-A) ^ (2 * k) = A ^ (2 * k) := by rw [pow_mul, neg_sq, pow_mul]
  have ho (k : ℕ) : (-A) ^ (2 * k + 1) = -(A ^ (2 * k + 1)) := by
    rw [pow_succ, he, mul_neg, pow_succ]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    refine ⟨?_, ((Commute.refl A).pow_left _).eq⟩
    rw [move_power _ hs, ho, mul_neg, neg_add_cancel]
  intro M hm
  obtain ⟨hm,hc⟩ := hm
  obtain ⟨a,ha⟩ := commute_poly hY M hc
  let N := ∑ i : Index b n, a i • (-A) ^ i.val
  have hN : Mᵀ * gram b n F = gram b n F * N := by
    unfold N
    rw [ha, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, move_power _ hs]
  have hneg : N + M = 0 := by
    rw [hN, ← Matrix.mul_add] at hm
    have e := congrArg (fun Z => gram b n F * Z) hm
    rw [← Matrix.mul_assoc, Pinned.gram_sq, Matrix.smul_mul, one_mul, mul_zero] at e
    split at e <;> simpa only [neg_smul, one_smul, neg_eq_zero] using e
  have hdiff : M - N ∈ S := by
    unfold N
    rw [ha, ← Finset.sum_sub_distrib]
    apply S.sum_mem
    intro i _
    by_cases hev : i.val % 2 = 0
    · have hi : i.val = 2 * (i.val / 2) := by omega
      rw [hi, he, sub_self]
      exact S.zero_mem
    · have hi : i.val = 2 * (i.val / 2) + 1 := by omega
      have hlt : i.val / 2 < n := by
        have hv := i.isLt
        cases b <;> simp only [size] at hv <;> omega
      have hm' : A ^ (2 * (i.val / 2) + 1) ∈ S :=
        Submodule.subset_span ⟨⟨i.val / 2,hlt⟩,rfl⟩
      rw [← smul_sub, hi, ho]
      exact S.smul_mem _ (S.sub_mem hm' (S.neg_mem hm'))
  rw [eq_neg_of_add_eq_zero_left hneg, sub_neg_eq_add, ← two_smul F M] at hdiff
  have h := S.smul_mem (2 : F)⁻¹ hdiff
  rw [inv_smul_smul₀ (by norm_num : (2 : F) ≠ 0)] at h
  exact h

end Principal
open Principal

/-- The odd powers give the full Lie centralizer of an opposite simple sum. -/
theorem splitCentralizer : SplitCentralizerStatement.{u} := by
  intro F _ _ b n c hc
  let A := ∑ i : Fin n, c i • negativeSimple b F i
  have hA : Shift A := opposite_shift c hc
  have hs : Aᵀ * gram b n F + gram b n F * A = 0 := Pinned.opposite_skew c
  let j : Fin n → Index b n := fun i => ⟨2 * i.val + 1, by cases b <;> simp only [size] <;> omega⟩
  have hj : Function.Injective j := by
    intro a b' e
    have : 2 * a.val + 1 = 2 * b'.val + 1 := congrArg Fin.val e
    exact Fin.ext (by omega)
  have hi : LinearIndependent F (fun i : Fin n => A ^ (2 * i.val + 1)) :=
    (independent hA).comp j hj
  have he := span_eq hA hs
  refine ⟨hs, nil_index hA, hi, he, ?_⟩
  change Module.finrank F (lieCentralizer A) = n
  rw [← he, finrank_span_eq_card hi, Fintype.card_fin]

end Langlands.Endoscopy.SplitBC
