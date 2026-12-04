import Langlands.Covering.KazhdanPatterson.UnitriangularRootGeneration
import Langlands.Covering.KazhdanPatterson.LowerUnipotentLift
import Langlands.Covering.KazhdanPatterson.IntegralRootLifts

/-! # Unitriangular subgroups with restricted entries -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)

variable {n : ℕ} {F : Type*} [Field F] (O : Subring F) (𝔞 : AddSubgroup F)

/-- A lower unitriangular matrix whose entries below the diagonal lie in `𝔞`. -/
def IsLowerUnitriangularIn (g : SpecialLinearGroup (Fin n) F) : Prop :=
  (∀ i j : Fin n, i < j → g i j = 0) ∧ (∀ i : Fin n, g i i = 1) ∧
    ∀ i j : Fin n, j < i → g i j ∈ 𝔞

variable {O 𝔞}

theorem IsLowerUnitriangularIn.entry_mem (h𝔞O : ∀ x ∈ 𝔞, x ∈ O)
    {g : SpecialLinearGroup (Fin n) F} (hg : IsLowerUnitriangularIn 𝔞 g) (i j : Fin n) :
    g i j ∈ O := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hg.1 i j h]
    exact O.zero_mem
  · rw [hg.2.1 i]
    exact O.one_mem
  · exact h𝔞O _ (hg.2.2 i j h)

theorem IsLowerUnitriangularIn.one : IsLowerUnitriangularIn 𝔞 (1 : SpecialLinearGroup (Fin n) F) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h.ne, fun _ => Matrix.one_apply_eq _,
    fun _ _ h => by
      change (1 : Matrix (Fin n) (Fin n) F) _ _ ∈ 𝔞
      rw [Matrix.one_apply_ne h.ne']
      exact 𝔞.zero_mem⟩

theorem IsLowerUnitriangularIn.mul (h𝔞O : ∀ x ∈ 𝔞, x ∈ O)
    (hO𝔞 : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞) {a b : SpecialLinearGroup (Fin n) F}
    (ha : IsLowerUnitriangularIn 𝔞 a) (hb : IsLowerUnitriangularIn 𝔞 b) :
    IsLowerUnitriangularIn 𝔞 (a * b) := by
  have hab (i j : Fin n) : (a * b : SpecialLinearGroup (Fin n) F) i j = ∑ k, a i k * b k j := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hji => ?_⟩
  · rw [hab]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with hik | hki
    · rw [ha.1 i k hik, zero_mul]
    · rw [hb.1 k j (lt_of_le_of_lt hki hij), mul_zero]
  · rw [hab, Finset.sum_eq_single i]
    · rw [ha.2.1, hb.2.1, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [hb.1 k i h, mul_zero]
      · rw [ha.1 i k h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [hab]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    rcases lt_trichotomy i k with hik | rfl | hki
    · rw [ha.1 i k hik, zero_mul]
      exact 𝔞.zero_mem
    · rw [ha.2.1, one_mul]
      exact hb.2.2 _ _ hji
    · rw [mul_comm]
      exact hO𝔞 _ (hb.entry_mem h𝔞O k j) _ (ha.2.2 i k hki)

/-- The root element of a lower root lies in the lower unitriangular matrices with entries
in `𝔞` when its parameter does. -/
theorem isLowerUnitriangularIn_transvection {i j : Fin n} (hij : j < i) {t : F} (ht : t ∈ 𝔞) :
    IsLowerUnitriangularIn 𝔞 (transvection hij.ne' t) := by
  have happ (k l : Fin n) : (transvection hij.ne' t : SpecialLinearGroup (Fin n) F) k l =
      (1 : Matrix (Fin n) (Fin n) F) k l + if i = k ∧ j = l then t else 0 := by
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply]
  refine ⟨fun k l hkl => ?_, fun k => ?_, fun k l hlk => ?_⟩
  · have hne : ¬(i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hkl hij.not_gt
    rw [happ, Matrix.one_apply_ne hkl.ne, ite_eq_right hne, add_zero]
  · have hne : ¬(i = k ∧ j = k) := by
      rintro ⟨rfl, h⟩
      exact hij.ne h
    rw [happ, Matrix.one_apply_eq, ite_eq_right hne, add_zero]
  · rw [happ, Matrix.one_apply_ne hlk.ne', zero_add]
    split_ifs
    · exact ht
    · exact 𝔞.zero_mem

/-- The submonoid of lower unitriangular matrices with entries in `𝔞` below the diagonal. -/
private def lowerSubmonoid (h𝔞O : ∀ x ∈ 𝔞, x ∈ O) (hO𝔞 : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞) :
    Submonoid (SpecialLinearGroup (Fin n) F) where
  carrier := {g | IsLowerUnitriangularIn 𝔞 g}
  one_mem' := IsLowerUnitriangularIn.one
  mul_mem' ha hb := IsLowerUnitriangularIn.mul h𝔞O hO𝔞 ha hb

/-- The matrices whose inverses lie in a submonoid form a submonoid. -/
private def inverseSubmonoid (S : Submonoid (SpecialLinearGroup (Fin n) F)) :
    Submonoid (SpecialLinearGroup (Fin n) F) where
  carrier := {g | g⁻¹ ∈ S}
  one_mem' := by
    change (1 : SpecialLinearGroup (Fin n) F)⁻¹ ∈ S
    rw [inv_one]
    exact S.one_mem
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ ∈ S
    rw [mul_inv_rev]
    exact S.mul_mem hb ha

theorem IsLowerUnitriangularIn.inv (h𝔞O : ∀ x ∈ 𝔞, x ∈ O)
    (hO𝔞 : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞) {a : SpecialLinearGroup (Fin n) F}
    (ha : IsLowerUnitriangularIn 𝔞 a) : IsLowerUnitriangularIn 𝔞 a⁻¹ :=
  lowerUnitriangular_mem_of_roots 𝔞 (inverseSubmonoid (lowerSubmonoid h𝔞O hO𝔞))
    (fun i j hij t ht => by
      change (transvection hij.ne' t)⁻¹ ∈ lowerSubmonoid h𝔞O hO𝔞
      rw [Matrix.SpecialLinearGroup.transvection_inv]
      exact isLowerUnitriangularIn_transvection hij (𝔞.neg_mem ht))
    a ha.1 ha.2.1 ha.2.2

/-- The group of lower unitriangular matrices with entries in `𝔞` below the diagonal, for an
additive subgroup `𝔞` of a subring `O` that is stable under multiplication by `O`. -/
def lowerUnitriangularIn (h𝔞O : ∀ x ∈ 𝔞, x ∈ O) (hO𝔞 : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞) :
    Subgroup (SpecialLinearGroup (Fin n) F) where
  carrier := {g | IsLowerUnitriangularIn 𝔞 g}
  one_mem' := IsLowerUnitriangularIn.one
  mul_mem' ha hb := IsLowerUnitriangularIn.mul h𝔞O hO𝔞 ha hb
  inv_mem' ha := IsLowerUnitriangularIn.inv h𝔞O hO𝔞 ha

variable (h𝔞O : ∀ x ∈ 𝔞, x ∈ O) (hO𝔞 : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞)

theorem mem_lowerUnitriangularIn {g : SpecialLinearGroup (Fin n) F} :
    g ∈ lowerUnitriangularIn h𝔞O hO𝔞 ↔ IsLowerUnitriangularIn 𝔞 g :=
  Iff.rfl

theorem lowerUnitriangularIn_le : lowerUnitriangularIn (n := n) h𝔞O hO𝔞 ≤ slLowerUnipotent n F :=
  fun _ hg => (mem_slLowerUnipotent_iff _).mpr ⟨hg.1, hg.2.1⟩

theorem transvection_mem_lowerUnitriangularIn {i j : Fin n} (hij : j < i) {t : F} (ht : t ∈ 𝔞) :
    transvection hij.ne' t ∈ lowerUnitriangularIn h𝔞O hO𝔞 :=
  isLowerUnitriangularIn_transvection hij ht

/-- Conjugation by a diagonal matrix whose entries are units of `O` preserves the lower
unitriangular matrices with entries in `𝔞`. -/
theorem diagonal_conj_mem_lowerUnitriangularIn {t a : SpecialLinearGroup (Fin n) F}
    {d : Fin n → Fˣ} (ht : toGL t = diagonalUnits d)
    (hd : ∀ i, (d i : F) ∈ O ∧ ((d i)⁻¹ : Fˣ).val ∈ O)
    (ha : a ∈ lowerUnitriangularIn h𝔞O hO𝔞) : t * a * t⁻¹ ∈ lowerUnitriangularIn h𝔞O hO𝔞 := by
  have happ (i j : Fin n) : (t * a * t⁻¹ : SpecialLinearGroup (Fin n) F) i j =
      (d i : F) * a i j * ((d j)⁻¹ : Fˣ) := by
    change (toGL (t * a * t⁻¹)) i j = _
    rw [map_mul, map_mul, map_inv, ht, ← map_inv, diagonalUnits_mul_mul_apply]
    rfl
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hji => ?_⟩
  · rw [happ, ha.1 i j hij, mul_zero, zero_mul]
  · rw [happ, ha.2.1 i, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [happ, mul_comm, ← mul_assoc]
    exact hO𝔞 _ (O.mul_mem (hd j).2 (hd i).1) _ (ha.2.2 i j hji)

/-- Conjugating by a simple upper root element with parameter in `O` sends a lower
unitriangular matrix with entries in `𝔞` into the same subgroup, provided the input matrix
vanishes at the opposite position `(k + 1, k)`. -/
theorem transvection_conj_mem_lowerUnitriangularIn {m : ℕ} (k : Fin m) {t : F} (ht : t ∈ O)
    {a : SpecialLinearGroup (Fin (m + 1)) F} (ha : a ∈ lowerUnitriangularIn h𝔞O hO𝔞)
    (ha0 : a k.succ k.castSucc = 0) :
    transvection (Fin.castSucc_lt_succ (i := k)).ne t * a *
        transvection (Fin.castSucc_lt_succ (i := k)).ne (-t) ∈ lowerUnitriangularIn h𝔞O hO𝔞 := by
  set i := k.castSucc with hi
  set j := k.succ with hj
  have hij : i < j := Fin.castSucc_lt_succ
  -- No index lies strictly between `i` and `j`.
  have hbetween (p : Fin (m + 1)) : i < p ↔ j ≤ p := by
    rw [hi, hj, Fin.castSucc_lt_iff_succ_le]
  have happ (p l : Fin (m + 1)) :
      (transvection hij.ne t * a * transvection hij.ne (-t) : SpecialLinearGroup (Fin (m + 1)) F)
          p l = a p l + (if p = i then t * a j l else 0) - if l = j then t * a p i else 0 := by
    change (Matrix.transvection i j t * (a : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      Matrix.transvection i j (-t)) p l = _
    by_cases hl : l = j
    · subst hl
      rw [Matrix.mul_transvection_apply_same]
      by_cases hp : p = i
      · subst hp
        rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same, ha0]
        simp
        ring
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hp,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hp]
        simp [hp]
        ring
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl]
      by_cases hp : p = i
      · subst hp
        rw [Matrix.transvection_mul_apply_same]
        simp [hl]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hp]
        simp [hp, hl]
  refine ⟨fun p l hpl => ?_, fun p => ?_, fun p l hlp => ?_⟩
  · rw [happ, ha.1 p l hpl]
    by_cases hp : p = i
    · subst hp
      by_cases hl : l = j
      · subst hl
        rw [ite_eq_left rfl, ite_eq_left rfl, ha.2.1, ha.2.1]
        ring
      · have hjl : j < l := lt_of_le_of_ne ((hbetween l).mp hpl) (Ne.symm hl)
        rw [ite_eq_left rfl, ite_eq_right hl, ha.1 j l hjl]
        ring
    · rw [ite_eq_right hp]
      by_cases hl : l = j
      · subst hl
        have hpi : p < i := lt_of_le_of_ne (not_lt.mp fun h => absurd hpl
          (not_lt.mpr ((hbetween p).mp h))) hp
        rw [ite_eq_left rfl, ha.1 p i hpi]
        ring
      · rw [ite_eq_right hl]
        ring
  · rw [happ, ha.2.1 p]
    by_cases hp : p = i
    · subst hp
      rw [ite_eq_left rfl, ite_eq_right hij.ne, ha0]
      ring
    · rw [ite_eq_right hp]
      by_cases hl : p = j
      · subst hl
        rw [ite_eq_left rfl, ha0]
        ring
      · rw [ite_eq_right hl]
        ring
  · rw [happ]
    refine 𝔞.sub_mem (𝔞.add_mem (ha.2.2 p l hlp) ?_) ?_
    · split_ifs with hp
      · subst hp
        have hli : l < i := hlp
        exact hO𝔞 t ht _ (ha.2.2 j l (hli.trans hij))
      · exact 𝔞.zero_mem
    · split_ifs with hl
      · subst hl
        have hip : i < p := hij.trans hlp
        exact hO𝔞 t ht _ (ha.2.2 p i hip)
      · exact 𝔞.zero_mem

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)

variable {n : ℕ} {F : Type*} [Field F] (O : Subring F)

/-- The upper unitriangular matrices with integral entries. -/
abbrev upperUnitriangularIn : Subgroup (SpecialLinearGroup (Fin n) F) :=
  slUpperUnipotent n F ⊓ integralSpecialLinear n O

theorem transvection_mem_upperUnitriangularIn {i j : Fin n} (hij : i < j) {t : F} (ht : t ∈ O) :
    transvection hij.ne t ∈ upperUnitriangularIn O :=
  ⟨transvection_mem_slUpperUnipotent hij t, transvection_mem_integralSpecialLinear O hij.ne t ht⟩

/-- An upper unitriangular matrix with integral entries lies in `upperUnitriangularIn O`. -/
theorem mem_upperUnitriangularIn_of_entries {b : SpecialLinearGroup (Fin n) F}
    (hb : b ∈ slUpperUnipotent n F) (hO : ∀ i j : Fin n, i < j → b i j ∈ O) :
    b ∈ upperUnitriangularIn O := by
  have h := (mem_slUpperUnipotent_iff b).mp hb
  exact upperUnitriangular_mem_of_roots O.toAddSubgroup (upperUnitriangularIn O).toSubmonoid
    (fun i j hij t ht => transvection_mem_upperUnitriangularIn O hij ht) b h.1 h.2 hO

/-- Conjugation by a diagonal matrix whose entries are units of `O` preserves the upper
unitriangular matrices with integral entries. -/
theorem diagonal_conj_mem_upperUnitriangularIn {t b : SpecialLinearGroup (Fin n) F}
    {d : Fin n → Fˣ} (ht : toGL t = diagonalUnits d)
    (hd : ∀ i, (d i : F) ∈ O ∧ ((d i)⁻¹ : Fˣ).val ∈ O)
    (hb : b ∈ upperUnitriangularIn O) : t * b * t⁻¹ ∈ upperUnitriangularIn O := by
  have happ (i j : Fin n) : (t * b * t⁻¹ : SpecialLinearGroup (Fin n) F) i j =
      (d i : F) * b i j * ((d j)⁻¹ : Fˣ) := by
    change (toGL (t * b * t⁻¹)) i j = _
    rw [map_mul, map_mul, map_inv, ht, ← map_inv, diagonalUnits_mul_mul_apply]
    rfl
  have hbu := (mem_slUpperUnipotent_iff b).mp hb.1
  refine mem_upperUnitriangularIn_of_entries O ((mem_slUpperUnipotent_iff _).mpr
    ⟨fun i j hji => ?_, fun i => ?_⟩) fun i j _ => ?_
  · rw [happ, hbu.1 i j hji, mul_zero, zero_mul]
  · rw [happ, hbu.2 i, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [happ]
    have hbO : b i j ∈ O := ((GeneralLinearGroup.mem_integralSubgroup (Fin n) O _).mp hb.2).1 i j
    exact O.mul_mem (O.mul_mem (hd i).1 hbO) (hd j).2

end Langlands.KazhdanPatterson
