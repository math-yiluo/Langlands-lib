import Langlands.Endoscopy.Real.RealEllipticSingularStatement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Diagram symmetry of a singular point of the type D Kostant section -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal (Index)
open EllipticFiltration EllipticKilling EllipticTriple
open scoped _root_.Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticSingular

variable {m : ℕ} {E Z : algebra m}

private theorem lowering_support (p : Principal E) {i j : Index m}
    (hij : matrix (nilpotent m) i j ≠ 0) : grade j - grade i = 1 := by
  have h := congrArg (fun X => matrix X i j) (p.triple.lie_lie_smul_f ℂ)
  change matrix ⁅grading m, nilpotent m⁆ i j = matrix (-((2 : ℂ) • nilpotent m)) i j at h
  rw [bracket, ← neg_smul (2 : ℂ) (nilpotent m),
    show matrix ((-(2 : ℂ)) • nilpotent m) = (-(2 : ℂ)) • matrix (nilpotent m) from
      map_smul LinearMap.toMatrix' _ (nilpotent m).val,
    Matrix.smul_apply, smul_eq_mul] at h
  have hc := mul_right_cancel₀ hij h
  have he : ((grade i - grade j : ℤ) : ℂ) = -1 := by linear_combination hc / 2
  have : grade i - grade j = -1 := by exact_mod_cast he
  omega

/-- The trace of the grading on grades at least `d` is positive as an integer.
In the commutator trace only the terms crossing the cut can contribute. -/
private theorem positive_step [NeZero m] (p : Principal E) (d : ℤ) (hd : 0 < d) (hm : d ≤ m) :
    ∃ i j, grade i = d ∧ grade j = d - 1 ∧ matrix E i j ≠ 0 ∧ matrix (nilpotent m) j i ≠ 0 := by
  let s := Finset.univ.filter fun i : Index m => d ≤ grade i
  have mem (i : Index m) : i ∈ s ↔ d ≤ grade i := by simp [s]
  have hs : s.Nonempty := by
    refine ⟨.inl (some 0), (mem _).mpr ?_⟩
    simpa [EllipticFiltration.grade, EllipticWord.level] using hm
  have hpos : 0 < ∑ i ∈ s, 2 * grade i :=
    Finset.sum_pos (fun i hi => by have := (mem i).mp hi; omega) hs
  have hne : (∑ i ∈ s, matrix (grading m) i i) ≠ 0 := by
    simp only [matrix_grading, Matrix.diagonal_apply_eq]
    exact_mod_cast hpos.ne'
  by_contra hn
  apply hne
  rw [← p.triple.lie_e_f, matrix_lie]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, matrix E i j * matrix (nilpotent m) j i := by
      refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ s) ?_).symm
      intro j _ hj
      by_contra h
      obtain ⟨he,hf⟩ := mul_ne_zero_iff.mp h
      have := p.support he
      rw [mem] at hi hj
      exact hn ⟨i, j, by omega, by omega, he, hf⟩
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp_rw [mul_comm (matrix E _ i)]
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro j _ hj
      by_contra h
      have := p.support (mul_ne_zero_iff.mp h).2
      rw [mem] at hi hj
      omega

private theorem step [NeZero m] (p : Principal E) (d : ℤ) (hl : -(m : ℤ) < d) (hu : d ≤ m) :
    ∃ i j, grade i = d ∧ grade j = d - 1 ∧ matrix E i j ≠ 0 ∧ matrix (nilpotent m) j i ≠ 0 := by
  by_cases hd : 0 < d
  · exact positive_step p d hd hu
  obtain ⟨i,j,hi,hj,he,hf⟩ := positive_step p (1 - d) (by omega) (by omega)
  rw [skew_entry] at he hf
  exact ⟨j.swap, i.swap, by rw [grade_swap]; omega, by rw [grade_swap]; omega,
    neg_ne_zero.mp he, neg_ne_zero.mp hf⟩

private abbrev a (m : ℕ) : Index m := .inl none
private abbrev b (m : ℕ) : Index m := .inr none

private def difference (m : ℕ) : Index m → ℂ := Pi.single (a m) 1 - Pi.single (b m) 1

private theorem difference_apply (X : algebra m) (i : Index m) :
    (matrix X *ᵥ difference m) i = matrix X i (a m) - matrix X i (b m) := by
  rw [difference, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

private theorem middle_equal (X : algebra m) :
    (matrix X *ᵥ difference m) (a m) = (matrix X *ᵥ difference m) (b m) := by
  have hab : matrix X (a m) (b m) = -matrix X (a m) (b m) := skew_entry X _ _
  have hba : matrix X (b m) (a m) = -matrix X (b m) (a m) := skew_entry X _ _
  have haa : matrix X (a m) (a m) = -matrix X (b m) (b m) := skew_entry X _ _
  rw [difference_apply, difference_apply]
  linear_combination haa - hab / 2 - hba / 2

private theorem middle_columns {X : algebra m} (h : Fixed X) {i : Index m} (hi : grade i ≠ 0) :
    matrix X i (a m) = matrix X i (b m) := by
  have hfix : EllipticKernel.flip m i = i := Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact hi rfl) (by rintro rfl; exact hi (by simp [EllipticFiltration.grade, EllipticWord.level]))
  have e := h.diagram i (b m)
  rw [hfix, EllipticKernel.flip, Equiv.swap_apply_right] at e
  exact e

private theorem kills_difference {X : algebra m} (h : Fixed X) :
    matrix X *ᵥ difference m = 0 := by
  funext i
  by_cases hi : grade i = 0
  · have hsym : matrix X (b m) (b m) = matrix X (a m) (a m) := by
      simpa only [EllipticKernel.flip, a, b, Equiv.swap_apply_left] using h.diagram (a m) (a m)
    have hab : matrix X (a m) (b m) = -matrix X (a m) (b m) := skew_entry X _ _
    have haa : matrix X (a m) (a m) = -matrix X (b m) (b m) := skew_entry X _ _
    have ha : (matrix X *ᵥ difference m) (a m) = 0 := by
      rw [difference_apply]
      linear_combination (haa - hsym - hab) / 2
    rcases middle_pair hi (show grade (a m) = 0 from rfl) with rfl | he
    · exact ha
    rw [← he]
    exact (middle_equal X).symm.trans ha
  rw [difference_apply, middle_columns h hi, sub_self, Pi.zero_apply]

private theorem same_grade {j k : Index m} (h : grade k = grade j) :
    k = j ∨ (grade j = 0 ∧ (k = a m ∧ j = b m ∨ k = b m ∧ j = a m)) := by
  rcases j with (_ | j) | (_ | j)
  · rcases middle_pair h (show grade (a m) = 0 from rfl) with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨rfl, Or.inr ⟨e.symm,rfl⟩⟩
  · exact Or.inl (EllipticPosition.grade_eq k j h)
  · have hz : grade (b m) = 0 := by simp [EllipticFiltration.grade, EllipticWord.level]
    rcases middle_pair (h.trans hz) hz with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨hz, Or.inl ⟨e.symm,rfl⟩⟩
  · have e := EllipticPosition.grade_eq k.swap j (by
      rw [grade_swap, h]
      simp [EllipticFiltration.grade, EllipticWord.level])
    exact Or.inl (by simpa using congrArg Sum.swap e)

/-- On the fixed hyperplane a nonzero step detects the whole input grade,
including the two equal coordinates at grade zero. -/
private theorem detects {X : algebra m} (h : Fixed X) {i j k : Index m}
    (hij : matrix X i j ≠ 0) (hne : grade i ≠ grade j)
    (hs : ∀ l, matrix X i l ≠ 0 → grade l = grade j)
    {x : Index m → ℂ} (hx : x (a m) = x (b m)) (hk : grade k = grade j) (hn : x k ≠ 0) :
    (matrix X *ᵥ x) i ≠ 0 := by
  let s := Finset.univ.filter fun l : Index m => grade l = grade j
  have mem (l) : l ∈ s ↔ grade l = grade j := by simp [s]
  have hj : x j ≠ 0 := by
    rcases same_grade hk with rfl | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hn
    · rwa [← hx]
    · rwa [hx]
  have const (l) (hl : l ∈ s) : matrix X i l * x l = matrix X i j * x j := by
    rcases same_grade ((mem l).mp hl) with rfl | ⟨hz,hpair⟩
    · rfl
    have he := middle_columns h (show grade i ≠ 0 by omega)
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [he,hx]
  change ∑ l, matrix X i l * x l ≠ 0
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun l _ hl =>
    mul_eq_zero_of_left (by by_contra h'; exact hl ((mem l).mpr (hs l h'))) _),
    Finset.sum_eq_card_nsmul const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨j,(mem j).mpr rfl⟩))
    (mul_ne_zero hij hj)

variable [NeZero m]

/-- The image of the negative line under a section point is killed by `E`
and lies in the fixed hyperplane, so it is supported in the top grade. -/
private theorem image_top (p : Principal E) (hz : Slice E Z) {k : Index m}
    (hk : (matrix Z *ᵥ difference m) k ≠ 0) : grade k = m := by
  have hker : matrix E *ᵥ (matrix Z *ᵥ difference m) = 0 := by
    have he := congrArg (fun M : Mat m => M *ᵥ difference m) ((slice_iff E Z).mp hz)
    simpa only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, kills_difference p.lowering,
      sub_zero, kills_difference p.raising, Matrix.mulVec_zero] using he
  have hu := EllipticPosition.grade_le k
  have hl := EllipticPosition.grade_le k.swap
  rw [grade_swap] at hl
  by_contra hn
  obtain ⟨i,j,hi,hj,he,_⟩ := step p (grade k + 1) (by omega) (by omega)
  have hne := detects p.raising he (by omega) (fun l h => by have := p.support h; omega)
    (middle_equal Z) (by omega : grade k = grade j) hk
  exact hne (congrFun hker i)

/-- Skewness pairs a kernel vector with the image of the negative line. -/
private theorem bottom_zero (p : Principal E) (hz : Slice E Z)
    (hn : matrix Z *ᵥ difference m ≠ 0) {w : Index m → ℂ} (hw : matrix Z *ᵥ w = 0)
    (i : Index m) (hi : grade i = -(m : ℤ)) : w i = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have only (l : Index m) (hl : (matrix Z *ᵥ difference m) l.swap ≠ 0) : l = i := by
    have he := image_top p hz hl
    rw [grade_swap] at he
    exact (same_grade (show grade l = grade i by omega)).resolve_right (by intro h; omega)
  have hne : (matrix Z *ᵥ difference m) i.swap ≠ 0 := by
    intro h
    apply hn
    funext l
    by_contra he
    have e := only l.swap (by simpa using he)
    rw [← e, Sum.swap_swap] at h
    exact he h
  have hsum : ∑ l : Index m, (matrix Z *ᵥ difference m) l.swap * w l = 0 := by
    have h (l : Index m) : (matrix Z *ᵥ difference m) l.swap =
        matrix Z (a m) l - matrix Z (b m) l := by
      rw [difference_apply, skew_entry Z _ (a m), skew_entry Z _ (b m), Sum.swap_swap, neg_sub_neg]
      rfl
    simp_rw [h, sub_mul, Finset.sum_sub_distrib]
    change (matrix Z *ᵥ w) (a m) - (matrix Z *ᵥ w) (b m) = 0
    rw [hw, Pi.zero_apply, Pi.zero_apply, sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun l _ hli => mul_eq_zero_of_left (not_ne_iff.mp fun h => hli (only l h)) (w l))] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hne

/-- The displacement cannot cancel the lowest nonzero step of `f`. -/
private theorem lowest (p : Principal E) (hz : Slice E Z) (x : Index m → ℂ)
    (hx : x (a m) = x (b m)) (hb : ∀ i, grade i = -(m : ℤ) → x i = 0)
    (ht : ∀ j, grade j < m → (matrix Z *ᵥ x) j = 0) : x = 0 := by
  by_contra hn
  let s := Finset.univ.filter fun i => x i ≠ 0
  have mem (l) : l ∈ s ↔ x l ≠ 0 := by simp [s]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s grade ⟨l,(mem l).mpr hl⟩
  have hnk := (mem k).mp hk
  have hlow := EllipticPosition.grade_le k.swap
  rw [grade_swap] at hlow
  have hb' : grade k ≠ -(m : ℤ) := fun h => hnk (hb k h)
  obtain ⟨i,j,hi,hj,_,hf⟩ := step p (grade k) (by omega) (EllipticPosition.grade_le k)
  have hne := detects p.lowering hf (by omega)
    (fun l h => by have := lowering_support p h; omega) hx hi.symm hnk
  have hc : (matrix (Z - nilpotent m) *ᵥ x) j = 0 := by
    change ∑ l, matrix (Z - nilpotent m) j l * x l = 0
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : x l = 0
    · rw [hl, mul_zero]
    have := hmin l ((mem l).mpr hl)
    exact mul_eq_zero_of_left (p.bound _ hz j l (by omega)) _
  rw [show matrix (Z - nilpotent m) = matrix Z - matrix (nilpotent m) from
    map_sub LinearMap.toMatrix' Z.val (nilpotent m).val, Matrix.sub_mulVec, Pi.sub_apply,
    ht j (by have := EllipticPosition.grade_le k; omega), zero_sub, neg_eq_zero] at hc
  exact hne hc

private theorem singular_kills (p : Principal E) (hz : Slice E Z) (hd : (matrix Z).det = 0) :
    matrix Z *ᵥ difference m = 0 := by
  obtain ⟨w,hnw,hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  by_contra hn
  let t := (w (a m) - w (b m)) / 2
  let x := w - t • difference m
  have hx : x (a m) = x (b m) := by
    simp [x, t, difference, a, b]
    ring
  have hb (i) (hi : grade i = -(m : ℤ)) : x i = 0 := by
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    have ha : i ≠ a m := by rintro rfl; change (0 : ℤ) = _ at hi; omega
    have hb : i ≠ b m := by rintro rfl; change (0 : ℤ) = _ at hi; omega
    simp [x, bottom_zero p hz hn hw i hi, difference, ha, hb]
  have ht (i) (hi : grade i < m) : (matrix Z *ᵥ x) i = 0 := by
    have he : (matrix Z *ᵥ difference m) i = 0 := by
      by_contra h
      exact hi.ne (image_top p hz h)
    rw [show x = w - t • difference m from rfl, Matrix.mulVec_sub, hw, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, he, smul_zero, sub_zero]
  have he : w = t • difference m := sub_eq_zero.mp (lowest p hz x hx hb ht)
  rw [he, Matrix.mulVec_smul] at hw
  have ht0 := (smul_eq_zero.mp hw).resolve_right hn
  exact hnw (by rw [he, ht0, zero_smul])

omit [NeZero m] in
private theorem diagram_of_kills (hz : matrix Z *ᵥ difference m = 0) (i j : Index m) :
    matrix Z (EllipticKernel.flip m i) (EllipticKernel.flip m j) = matrix Z i j := by
  have cols (k : Index m) : matrix Z k (a m) = matrix Z k (b m) := by
    rw [← sub_eq_zero, ← difference_apply, hz, Pi.zero_apply]
  have fix (k l : Index m) : matrix Z k (EllipticKernel.flip m l) = matrix Z k l := by
    unfold EllipticKernel.flip
    by_cases ha : l = a m
    · rw [ha, a, Equiv.swap_apply_left]; exact (cols k).symm
    by_cases hb : l = b m
    · rw [hb, b, Equiv.swap_apply_right]; exact cols k
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hs : (EllipticKernel.flip m i).swap = EllipticKernel.flip m i.swap := by
    rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip, Equiv.swap_apply_def]
  rw [fix, skew_entry, hs, fix, ← skew_entry]

end EllipticSingular

open EllipticSingular

/-- A singular vector matrix on the section is fixed by the diagram involution. -/
theorem realEllipticSingular : RealEllipticSingularStatement := by
  intro m _ E Z p hz hd
  exact diagram_of_kills (singular_kills p hz hd)

end Langlands.Endoscopy.Real
