import Langlands.LocalFactor.RealPairLFactorNormalization

/-! # Normalization of the real pair epsilon factor

Splitting induced blocks of weight zero and replacing negative weights by positive weights
preserve the real pair epsilon factor in either slot. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.LocalFactor.Archimedean

open Langlands.Archimedean

namespace RealPairEpsilonNormalization

variable (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ)

/-- The sign of `a`, as a complex number. -/
def sg : ℂ := (((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ)

/-- The absolute value of `a`, as a complex number. -/
def ab : ℂ := ((|(a : ℝ)| : ℝ) : ℂ)

theorem ab_ne_zero : ab a ≠ 0 := by
  unfold ab
  exact_mod_cast abs_ne_zero.mpr a.ne_zero

theorem sg_sq : sg a ^ 2 = 1 := by
  unfold sg
  have ha : |(a : ℝ)| ≠ 0 := abs_ne_zero.mpr a.ne_zero
  have h : ((a : ℝ) / |(a : ℝ)|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 a.ne_zero)]
  exact_mod_cast h

theorem sg_zpow_neg (w : ℤ) : sg a ^ (-w) = sg a ^ w := by
  have h : sg a ^ w * sg a ^ w = 1 := by
    rw [← mul_zpow, ← sq, sg_sq, one_zpow]
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right h

theorem ab_cpow_two_mul (u : ℂ) : ab a ^ (2 * u) = ab a ^ u * ab a ^ u := by
  rw [two_mul, Complex.cpow_add _ _ (ab_ne_zero a)]

/-- The closed form of the epsilon factor of a real character block of parity `p` and
exponent `u`. -/
def charEps (p : Fin 2) (u : ℂ) : ℂ :=
  (c : ℂ) * (sg a ^ p.val * ab a ^ u) * ab a ^ (s - 1) * Complex.I ^ p.val

/-- The closed form of the epsilon factor of a real induced block of weight `w` and exponent
`u`. -/
def indEps (w : ℤ) (u : ℂ) : ℂ :=
  (c : ℂ) ^ 2 * (sg a * (sg a ^ w * ab a ^ (2 * u))) * ab a ^ (2 * (s - 1)) *
    Complex.I ^ (w.natAbs + 1)

theorem indEps_neg (w : ℤ) (u : ℂ) : indEps a c s (-w) u = indEps a c s w u := by
  unfold indEps
  rw [sg_zpow_neg, Int.natAbs_neg]

theorem coe_epsilon_character (d : RealCharacterData) :
    ((RealBlock.character d).epsilon a c hc s : ℂ) = charEps a c s d.parity d.exponent := by
  change (d.epsilon a c hc s : ℂ) = _
  rw [RealCharacterData.coe_epsilon, d.character_eq a]
  rfl

theorem coe_epsilon_induced (d : ComplexCharacterData) :
    ((RealBlock.induced d).epsilon a c hc s : ℂ) = indEps a c s d.weight d.exponent := by
  change (d.realInducedEpsilon a c hc s : ℂ) = _
  rw [ComplexCharacterData.coe_realInducedEpsilon, d.character_eq (realToComplex a)]
  have h1 : ((realToComplex a : ℂˣ) : ℂ) = ((a : ℝ) : ℂ) := rfl
  have h2 : (‖((a : ℝ) : ℂ)‖ : ℂ) = ab a := by
    unfold ab
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 : ((a : ℝ) : ℂ) / ab a = sg a := by
    unfold sg ab
    push_cast
    rfl
  unfold indEps
  rw [h1, h2, h3]
  rfl

/-- The epsilon factor of a list of real blocks, as a product of complex numbers. -/
theorem coe_realEpsilon_eq_prod (xs : List RealBlock) :
    (realEpsilon xs a c hc s : ℂ) = (xs.map fun x => (x.epsilon a c hc s : ℂ)).prod := by
  induction xs with
  | nil => simp [realEpsilon]
  | cons x xs ih => rw [realEpsilon_cons, Units.val_mul, ih, List.map_cons, List.prod_cons]

theorem coe_realEpsilon_flatMap {α : Type*} (xs : List α) (f : α → List RealBlock) :
    (realEpsilon (xs.flatMap f) a c hc s : ℂ) =
      (xs.map fun x => (realEpsilon (f x) a c hc s : ℂ)).prod := by
  induction xs with
  | nil => simp [realEpsilon]
  | cons x xs ih =>
    rw [List.flatMap_cons, realEpsilon_append, Units.val_mul, ih, List.map_cons, List.prod_cons]

/-- The epsilon factor of the tensor product of two real blocks. -/
def pairBlockEpsilon (x y : RealBlock) : ℂ := (realEpsilon (x.tensor y) a c hc s : ℂ)

theorem coe_realPairEpsilon (xs ys : List RealBlock) :
    (realPairEpsilon xs ys a c hc s : ℂ) =
      (xs.map fun x => (ys.map fun y => pairBlockEpsilon a c hc s x y).prod).prod := by
  unfold realPairEpsilon realPairBlocks
  rw [coe_realEpsilon_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [coe_realEpsilon_flatMap]
  rfl

theorem pairBlockEpsilon_char_char (d e : RealCharacterData) :
    pairBlockEpsilon a c hc s (.character d) (.character e) =
      charEps a c s (d.parity + e.parity) (d.exponent + e.exponent) := by
  simp only [pairBlockEpsilon, RealBlock.tensor, realEpsilon_singleton, coe_epsilon_character,
    RealCharacterData.mul]

theorem pairBlockEpsilon_char_ind (d : RealCharacterData) (f : ComplexCharacterData) :
    pairBlockEpsilon a c hc s (.character d) (.induced f) =
      indEps a c s f.weight (f.exponent + d.exponent) := by
  simp only [pairBlockEpsilon, RealBlock.tensor, realEpsilon_singleton, coe_epsilon_induced,
    ComplexCharacterData.twistReal]

theorem pairBlockEpsilon_ind_char (d : ComplexCharacterData) (e : RealCharacterData) :
    pairBlockEpsilon a c hc s (.induced d) (.character e) =
      indEps a c s d.weight (d.exponent + e.exponent) := by
  simp only [pairBlockEpsilon, RealBlock.tensor, realEpsilon_singleton, coe_epsilon_induced,
    ComplexCharacterData.twistReal]

theorem pairBlockEpsilon_ind_ind (d f : ComplexCharacterData) :
    pairBlockEpsilon a c hc s (.induced d) (.induced f) =
      indEps a c s (d.weight + f.weight) (d.exponent + f.exponent) *
        indEps a c s (d.weight + -f.weight) (d.exponent + f.exponent) := by
  simp only [pairBlockEpsilon, RealBlock.tensor, realEpsilon_cons,
    Units.val_mul, coe_epsilon_induced, ComplexCharacterData.mul, ComplexCharacterData.conj]
  rw [show (realEpsilon [] a c hc s : ℂ) = 1 by simp [realEpsilon], mul_one]

theorem pairBlockEpsilon_comm (x y : RealBlock) :
    pairBlockEpsilon a c hc s x y = pairBlockEpsilon a c hc s y x := by
  rcases x with d | d <;> rcases y with e | e
  · rw [pairBlockEpsilon_char_char, pairBlockEpsilon_char_char, add_comm d.parity,
      add_comm d.exponent]
  · rfl
  · rfl
  · rw [pairBlockEpsilon_ind_ind, pairBlockEpsilon_ind_ind, add_comm e.weight d.weight,
      add_comm e.exponent d.exponent, ← indEps_neg a c s (e.weight + -d.weight),
      show -(e.weight + -d.weight) = d.weight + -e.weight by ring]

/-- The two character blocks of the expansion of an induced block of weight zero have the
epsilon factor of the induced block, against a character block. -/
theorem charEps_mul_charEps_parity (p : Fin 2) (u : ℂ) :
    charEps a c s (1 + p) u * charEps a c s (0 + p) u = indEps a c s 0 u := by
  unfold charEps indEps
  rw [ab_cpow_two_mul, ab_cpow_two_mul]
  fin_cases p <;> simp <;> ring

theorem prod_pairBlockEpsilon_normalize (x y : RealBlock) :
    ((realBlockNormalize x).map fun x' => pairBlockEpsilon a c hc s x' y).prod =
      pairBlockEpsilon a c hc s x y := by
  rcases x with d | d
  · simp [realBlockNormalize, realBlockExpand, RealBlock.positiveWeight]
  by_cases hw : d.weight = 0
  · simp only [realBlockNormalize, realBlockExpand, ite_eq_left hw, List.map_cons, List.map_nil,
      RealBlock.positiveWeight, List.prod_cons, List.prod_nil, mul_one]
    rcases y with e | f
    · rw [pairBlockEpsilon_char_char, pairBlockEpsilon_char_char, pairBlockEpsilon_ind_char, hw]
      exact charEps_mul_charEps_parity a c s e.parity _
    · rw [pairBlockEpsilon_char_ind, pairBlockEpsilon_char_ind, pairBlockEpsilon_ind_ind, hw,
        zero_add, zero_add, indEps_neg]
      simp only [RealJacquetFrobenius.charData]
      rw [add_comm f.exponent]
  · by_cases hneg : d.weight < 0
    · simp only [realBlockNormalize, realBlockExpand, ite_eq_right hw, List.map_cons, List.map_nil,
        RealBlock.positiveWeight, ite_eq_left hneg, List.prod_cons, List.prod_nil, mul_one]
      rcases y with e | f
      · rw [pairBlockEpsilon_ind_char, pairBlockEpsilon_ind_char]
        simp only [ComplexCharacterData.conj]
        rw [indEps_neg]
      · rw [pairBlockEpsilon_ind_ind, pairBlockEpsilon_ind_ind]
        simp only [ComplexCharacterData.conj]
        rw [mul_comm, ← indEps_neg a c s (d.weight + f.weight),
          ← indEps_neg a c s (d.weight + -f.weight)]
        congr 2 <;> ring
    · simp [realBlockNormalize, realBlockExpand, hw, RealBlock.positiveWeight, hneg]

theorem prod_prod_comm {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℂ) :
    (xs.map fun x => (ys.map fun y => f x y).prod).prod =
      (ys.map fun y => (xs.map fun x => f x y).prod).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [List.prod_map_mul]

end RealPairEpsilonNormalization

open RealPairEpsilonNormalization

/-- The real pair epsilon factor is symmetric in the two presentations. -/
theorem realPairEpsilon_comm (xs ys : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (s : ℂ) : realPairEpsilon xs ys a c hc s = realPairEpsilon ys xs a c hc s := by
  apply Units.ext
  rw [coe_realPairEpsilon, coe_realPairEpsilon, prod_prod_comm xs ys]
  apply congrArg List.prod
  apply List.map_congr_left
  intro y _
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  exact pairBlockEpsilon_comm a c hc s x y

/-- Normalizing the first presentation preserves its real pair epsilon factor. -/
theorem realPairEpsilon_normalize_left (xs ys : List RealBlock) (a : ℝˣ) (c : NNReal)
    (hc : 0 < c) (s : ℂ) :
    realPairEpsilon (xs.flatMap realBlockNormalize) ys a c hc s =
      realPairEpsilon xs ys a c hc s := by
  apply Units.ext
  rw [coe_realPairEpsilon, coe_realPairEpsilon, List.map_flatMap, List.flatMap,
    List.prod_flatten, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  change ((realBlockNormalize x).map
    fun x' => (ys.map fun y => pairBlockEpsilon a c hc s x' y).prod).prod =
    (ys.map fun y => pairBlockEpsilon a c hc s x y).prod
  rw [prod_prod_comm (realBlockNormalize x) ys]
  simp only [prod_pairBlockEpsilon_normalize]

/-- Normalizing the second presentation preserves its real pair epsilon factor. -/
theorem realPairEpsilon_normalize_right (xs ys : List RealBlock) (a : ℝˣ) (c : NNReal)
    (hc : 0 < c) (s : ℂ) :
    realPairEpsilon xs (ys.flatMap realBlockNormalize) a c hc s =
      realPairEpsilon xs ys a c hc s := by
  rw [realPairEpsilon_comm xs, realPairEpsilon_normalize_left, realPairEpsilon_comm ys]

/-- Permutation of the normalized presentations in both slots preserves the real pair
epsilon factor. -/
theorem realPairEpsilon_eq_of_normalize_perm {xs xs' ys ys' : List RealBlock}
    (hx : (xs.flatMap realBlockNormalize).Perm (xs'.flatMap realBlockNormalize))
    (hy : (ys.flatMap realBlockNormalize).Perm (ys'.flatMap realBlockNormalize))
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon xs ys a c hc s = realPairEpsilon xs' ys' a c hc s := by
  rw [← realPairEpsilon_normalize_left xs, ← realPairEpsilon_normalize_right _ ys,
    ← realPairEpsilon_normalize_left xs', ← realPairEpsilon_normalize_right _ ys']
  exact realPairEpsilon_perm hx hy a c hc s

end Langlands.LocalFactor.Archimedean
