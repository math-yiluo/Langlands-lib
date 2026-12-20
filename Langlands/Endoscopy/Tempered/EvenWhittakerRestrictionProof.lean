import Langlands.Endoscopy.Tempered.EvenWhittakerRestrictionStatement

/-! # The even orthogonal Whittaker datum on the connected Levi -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GeneralLinear Whittaker EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

namespace EvenRestriction

variable {m n : ℕ} {F : Type u} [Field F] {d : Fˣ}

/-- Positions through the first coordinate of the binary plane. -/
private def first (m k : ℕ) : Index m :=
  if h : k < m then .inl (some ⟨k, h⟩) else .inl none

private theorem pos_first {k : ℕ} (hk : k ≤ m) : position m (first m k) = k := by
  unfold first
  split <;> simp only [position]
  omega

private def total (A : Index m → Space m F) : F :=
  ∑ i : Fin m, A (first m (i.val + 1)) (first m i.val)

section Matrices
variable [NeZero (2 : F)]

/-- Columns indexed by rational basis vectors, with the column index first. -/
private def cols (g : points m d) (y : Index m) : Space m F :=
  fun x => g.val.val (coord m x) (coord m y)

private theorem cols_one (y x : Index m) : cols (1 : points m d) y x = if x = y then 1 else 0 := by
  change (1 : Matrix (Coord m) (Coord m) F) (coord m x) (coord m y) = _
  simp only [Matrix.one_apply, (Comparison.coord_injective m).eq_iff]

private theorem mem_iff (g : points m d) : g ∈ unipotent m d ↔
    ∀ y x, position m y ≤ position m x → cols g y x = cols (1 : points m d) y x := by
  constructor
  · intro h y x hxy
    rw [cols_one]
    rcases hxy.lt_or_eq with hlt | he
    · rw [ite_eq_right (show x ≠ y from fun e => hlt.ne (congrArg _ e.symm))]
      exact h.1 (show coord m y < coord m x from hlt)
    · have he' := Comparison.coord_injective m (show coord m y = coord m x from Fin.ext he)
      subst y
      rw [ite_eq_left rfl]
      exact h.2 _
  · intro h
    constructor
    · intro i j hji
      obtain ⟨x, rfl⟩ := (Comparison.coordEquiv m).surjective i
      obtain ⟨y, rfl⟩ := (Comparison.coordEquiv m).surjective j
      have hne : x ≠ y := fun e => hji.ne (congrArg (Comparison.coordEquiv m) e.symm)
      exact (h y x hji.le).trans ((cols_one y x).trans (ite_eq_right hne))
    · intro i
      obtain ⟨x, rfl⟩ := (Comparison.coordEquiv m).surjective i
      exact (h x x le_rfl).trans ((cols_one x x).trans (ite_eq_left rfl))

private theorem char_val (ψ : AddChar F ℂ) (g : unipotent m d) :
    (whittaker m d ψ g : ℂ) = ψ (total (cols g.val)) := by
  change ψ (((∏ i : Fin m, coordinate d i) g).toAdd) = _
  simp only [MonoidHom.finsetProd_apply, toAdd_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold cols
  have he (k : ℕ) (h : k ≤ m) : coord m (first m k) =
      ⟨k, by simp only [SplitBC.size]; omega⟩ := Fin.ext (pos_first h)
  rw [he _ i.isLt.le, he _ i.isLt]
  rfl

private theorem special_cols (h : special m d) (y x : Index m) :
    cols (Comparison.specialEquiv m d h) y x = h.val.val (Pi.single y 1) x := by
  unfold cols
  rw [Comparison.specialEquiv_apply, Comparison.rep_apply, matrix, LinearMap.toMatrix'_apply]
  rfl

private theorem reflect_cols (g : points m d) (y x : Index m) :
    cols (matrixReflection m d g) y x =
      (if x = .inr none then (-1 : F) else 1) *
      ((if y = .inr none then (-1 : F) else 1) * cols g y x) := by
  obtain ⟨h, rfl⟩ := (Comparison.specialEquiv m d).surjective g
  have he : component m d (-1) = epsilon m d := by simp [component]
  have hy : (reflect m F).symm (Pi.single y 1) =
      (if y = .inr none then (-1 : F) else 1) • (Pi.single y 1 : Space m F) := by
    funext i
    by_cases hi : i = y <;> simp [reflect, hi]
  simp only [matrixReflection, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [special_cols, special_cols]
  change ((component m d (-1) * h.val * (component m d (-1))⁻¹).val (Pi.single y 1)) x = _
  rw [he]
  change reflect m F (h.val.val ((reflect m F).symm (Pi.single y 1))) x = _
  rw [hy, map_smul]
  by_cases hx : x = .inr none <;> by_cases hy' : y = .inr none <;> simp [reflect, hx, hy']

private theorem reflection (m : ℕ) (d : Fˣ) (ψ : AddChar F ℂ) :
    PreservesCharacter (matrixReflection m d).toMonoidHom (unipotent m d) (whittaker m d ψ) := by
  constructor
  · ext g
    change matrixReflection m d g ∈ unipotent m d ↔ _
    rw [mem_iff, mem_iff]
    have h (y x : Index m) : cols (matrixReflection m d g) y x = cols (1 : points m d) y x ↔
        cols g y x = cols (1 : points m d) y x := by
      rw [reflect_cols, cols_one]
      by_cases hxy : x = y
      · subst x
        split_ifs <;> simp_all
      · simp only [ite_eq_right hxy]; split_ifs <;> simp
    simp only [h]
  · intro g hg
    apply Units.ext
    rw [char_val, char_val]
    change ψ (total (cols (matrixReflection m d g.val))) = _
    congr 1
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    have h (k) : first m k ≠ .inr none := by unfold first; split <;> simp
    simp [reflect_cols, h]

end Matrices

/-! ## The paired part -/

open Cuts

private def paired (m : ℕ) (d : Fˣ) (r : F) (c : Cuts n) (a : c.Blocks F)
    (y : Index m) : Space m F :=
  c.pairedAction d (leftAxis m r) (rightAxis m r) a (Pi.single y 1)

private theorem pair_right (d : Fˣ) (r : F) (y : Index m) {k : ℕ} (hk : k < m) :
    pairing m d (Pi.single y 1) (rightAxis m r k) =
      (Pi.single y 1 : Space m F) (.inl (some ⟨k, hk⟩)) := by
  simp [rightAxis, hk, pairing, Pi.single_apply]

private theorem pair_left (d : Fˣ) (r : F) (y : Index m) {k : ℕ} (hk : k < m) :
    pairing m d (Pi.single y 1) (leftAxis m r k) =
      (Pi.single y 1 : Space m F) (.inr (some ⟨k, hk⟩)) := by
  simp [leftAxis, hk, pairing, Pi.single_apply]

private theorem upper_eq {l : ℕ} {a : GeneralLinear l F} (ha : a ∈ upperUnipotent l F)
    {i j : Fin l} (h : j ≤ i) : a.val i j = (1 : GeneralLinear l F).val i j := by
  rcases h.lt_or_eq with h | rfl
  · exact (ha.1 h).trans (Matrix.one_apply_ne h.ne').symm
  · exact (ha.2 _).trans (Matrix.one_apply_eq _).symm

private theorem slot_bound (c : Cuts n) (b : c.ends) (i : Fin (c.width b)) :
    c.start b + i.val < c.last :=
  SplitBC.LeviBlocks.blockPos_lt_last (b := .sp) c b i

private theorem pair_right_zero (d : Fˣ) (r : F) (y : Index m) {k : ℕ} (hk : k ≤ m)
    (h : position m y < k) : pairing m d (Pi.single y 1) (rightAxis m r k) = 0 := by
  rcases hk.lt_or_eq with hl | rfl
  · have hy : y ≠ .inl (some ⟨k, hl⟩) := by rintro rfl; exact lt_irrefl _ h
    simp [pair_right d r y hl, Ne.symm hy]
  · rcases y with (_ | i) | (_ | i) <;> simp only [position] at h <;> try omega
    simp [pairing, rightAxis, Pi.single_apply]

private theorem right_zero (r : F) (x : Index m) {k : ℕ} (hk : k ≤ m)
    (h : 2 * m + 1 - k < position m x) : rightAxis m r k x = 0 := by
  unfold rightAxis
  split
  · rename_i hi
    have hx : x ≠ .inr (some ⟨k, hi⟩) := by rintro rfl; exact lt_irrefl _ h
    simp [hx]
  · have hx : x ≠ .inl none := by rintro rfl; simp only [position] at h; omega
    have hx' : x ≠ .inr none := by rintro rfl; simp only [position] at h; omega
    simp [hx, hx']

/-- On and below the diagonal a pair of upper unitriangular blocks acts like the identity pair. -/
private theorem paired_upper (d : Fˣ) (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (a : c.Blocks F) (ha : ∀ b, a b ∈ upperUnipotent (c.width b) F)
    (y x : Index m) (h : position m y ≤ position m x) :
    paired m d r c a y x = paired m d r c 1 y x := by
  simp only [paired, pairedAction, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.one_apply, inv_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) ?_ ?_
  · rcases le_or_gt j i with hji | hij
    · rw [upper_eq (ha b) hji]
    have hi : c.start b + i.val < c.start b + j.val := Nat.add_lt_add_left hij _
    have hj : c.start b + j.val ≤ m := Nat.le_of_lt_succ ((slot_bound c b j).trans_le hc)
    by_cases he : x = .inl (some ⟨c.start b + i.val, hi.trans_le hj⟩)
    · subst x
      rw [pair_right_zero d r y hj (h.trans_lt hi)]
      simp
    · simp [leftAxis, hi.trans_le hj, he]
  · rcases le_or_gt i j with hij | hji
    · rw [upper_eq (inv_mem (ha b)) hij]
    have hj : c.start b + j.val < c.start b + i.val := Nat.add_lt_add_left hji _
    have hi : c.start b + i.val ≤ m := Nat.le_of_lt_succ ((slot_bound c b i).trans_le hc)
    rw [pair_left _ _ _ (hj.trans_le hi)]
    by_cases he : y = .inr (some ⟨c.start b + j.val, hj.trans_le hi⟩)
    · subst y
      change 2 * m + 1 - (c.start b + j.val) ≤ position m x at h
      rw [right_zero r x hi (by omega)]
      simp
    · simp [Ne.symm he]

section Read

variable [NeZero (2 : F)]

/-- The positive coordinate functional, including the left wing coordinate. -/
private def read (m : ℕ) (r : F) (k : ℕ) : Space m F →ₗ[F] F where
  toFun x := x (first m k) + (if k = m then r else 0) * x (.inr none)
  map_add' x y := by simp only [Pi.add_apply, mul_add]; ring
  map_smul' t x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [NeZero (2 : F)] in
private theorem read_lt (r : F) {i : ℕ} (hi : i < m) (x : Space m F) :
    read m r i x = x (first m i) := by simp [read, hi.ne]

private theorem read_axes {r : F} {i k : ℕ} (hi : i ≤ m) (hk : k ≤ m) (hr : k < m ∨ r ≠ 0) :
    read m r i (leftAxis m r k) = (if i = k then 1 else 0) ∧
    read m r i (rightAxis m r k) = 0 := by
  rcases hk.lt_or_eq with hl | rfl
  · rcases hi.lt_or_eq with h | rfl
    · simp [read, leftAxis, rightAxis, first, hl, h, Fin.ext_iff, Pi.single_apply]
    · simp [read, leftAxis, rightAxis, first, hl, hl.ne']
  · have hr' : r ≠ 0 := hr.resolve_left (lt_irrefl _)
    rcases hi.lt_or_eq with h | rfl
    · simp [read, leftAxis, rightAxis, first, h, h.ne]
    · simp [read, leftAxis, rightAxis, first]
      constructor <;> field_simp <;> ring

private theorem first_pair (d : Fˣ) (r : F) {i k : ℕ} (hi : i ≤ m) (hk : k ≤ m) :
    pairing m d (Pi.single (first m i) 1) (rightAxis m r k) = if i = k then 1 else 0 := by
  rcases hk.lt_or_eq with hl | rfl
  · rw [pair_right _ _ _ hl]
    rcases hi.lt_or_eq with h | rfl
    · simp [first, h, Pi.single_apply, Fin.ext_iff, eq_comm]
    · simp [first, hl.ne']
  · rcases hi.lt_or_eq with h | rfl
    · simp [pairing, rightAxis, first, h, h.ne, Pi.single_apply]
    · simp [pairing, rightAxis, first, Pi.single_apply]
      field_simp

/-- Reading positive coordinates removes the entire inverse-transpose summand. -/
private theorem paired_read (d : Fˣ) (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (hr : c.last ≤ m ∨ r ≠ 0) (a : c.Blocks F) {p q : ℕ} (hp : p ≤ m) (hq : q ≤ m) :
    read m r p (paired m d r c a (first m q)) =
      ∑ b : c.ends, ∑ i : Fin (c.width b), ∑ j : Fin (c.width b),
        if p = c.start b + i.val then
          if q = c.start b + j.val then (a b).val i j else 0 else 0 := by
  simp only [paired, pairedAction, map_sum, map_add, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  have h (k : Fin (c.width b)) : c.start b + k.val ≤ m :=
    Nat.le_of_lt_succ ((slot_bound c b k).trans_le hc)
  obtain ⟨hu, hv⟩ := read_axes hp (h i) (hr.imp_left (slot_bound c b i).trans_le)
  rw [hu, hv, first_pair _ _ hq (h j)]
  split_ifs <;> simp

private theorem paired_entry (d : Fˣ) (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (hr : c.last ≤ m ∨ r ≠ 0) (a : c.Blocks F) (b : c.ends) (i j : Fin (c.width b)) :
    read m r (c.start b + i.val) (paired m d r c a (first m (c.start b + j.val))) =
      (a b).val i j := by
  have h (k : Fin (c.width b)) : c.start b + k.val ≤ m :=
    Nat.le_of_lt_succ ((slot_bound c b k).trans_le hc)
  rw [paired_read d r c hc hr a (h i) (h j), Fintype.sum_eq_single b]
  · simp [Fin.val_inj]
  · intro t htb
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ite_eq_right ?_
    intro he
    have he' := SplitBC.LeviBlocks.blockPos_injective (b := .sp) c
      (s := ⟨b, i⟩) (s' := ⟨t, k⟩) (Fin.ext he)
    exact htb (congrArg Sigma.fst he'.symm)

/-- The positive columns alone detect upper unitriangularity of the GL blocks. -/
private theorem recover (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (hr : c.last ≤ m ∨ r ≠ 0) (a : c.Blocks F) {g : points m d} (hg : g ∈ unipotent m d)
    (he : ∀ k < c.last, cols g (first m k) = paired m d r c a (first m k)) :
    ∀ b, a b ∈ upperUnipotent (c.width b) F := by
  intro b
  have eq (i j : Fin (c.width b)) (hji : j ≤ i) :
      (a b).val i j = if i = j then 1 else 0 := by
    let p := c.start b + i.val
    let q := c.start b + j.val
    have hp : p ≤ m := Nat.le_of_lt_succ ((slot_bound c b i).trans_le hc)
    have hq : q ≤ p := Nat.add_le_add_left hji _
    rw [← paired_entry d r c hc hr, ← he _ (slot_bound c b j)]
    have h := (mem_iff _).mp hg (first m q)
    have hpq := (pos_first (hq.trans hp)).trans_le (hq.trans_eq (pos_first hp).symm)
    have hqm : position m (first m q) ≤ position m (.inr none) := hpq.trans
      ((pos_first hp).trans_le (hp.trans (Nat.le_succ _)))
    have hij : first m p = first m q ↔ i = j := by
      refine ⟨fun e => Fin.ext (Nat.add_left_cancel ((pos_first hp).symm.trans
        ((congrArg (position m) e).trans (pos_first (hq.trans hp))))), ?_⟩
      rintro rfl
      rfl
    have hne : (.inr none : Index m) ≠ first m q := by unfold first; split <;> simp
    change cols g (first m q) (first m p) + (if p = m then r else 0) *
      cols g (first m q) (.inr none) = _
    rw [h _ hpq, h _ hqm, cols_one, cols_one]
    simp [hij, hne]
  constructor
  · intro i j h
    exact (eq i j h.le).trans (ite_eq_right h.ne')
  · intro i
    exact (eq i i le_rfl).trans (ite_eq_left rfl)

/-- Interchange the ambient row sum with the block and local entry sums. -/
private theorem total_paired (d : Fˣ) (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (hr : c.last ≤ m ∨ r ≠ 0) (a : c.Blocks F) :
    total (paired m d r c a) = ∑ b, ∑ i : Fin (c.width b), ∑ j : Fin (c.width b),
      if j.val = i.val + 1 then (a b).val i j else 0 := by
  unfold total
  have he (k : Fin m) := (read_lt r k.isLt (paired m d r c a (first m (k.val + 1)))).symm.trans
    (paired_read d r c hc hr a k.isLt.le k.isLt)
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : c.start b + i.val < m
  · let k : Fin m := ⟨_, hi⟩
    rw [Fintype.sum_eq_single k]
    · simp [k, Nat.add_assoc, eq_comm]
    · intro l hne
      exact ite_eq_right (fun e => hne (Fin.ext e))
  · have hj := (slot_bound c b j).trans_le hc
    rw [ite_eq_right (show j.val ≠ i.val + 1 by omega)]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

omit [NeZero (2 : F)] in
private theorem char_sum (ψ : AddChar F ℂ) {I : Type} [Fintype I] (f : I → F) :
    ψ (∑ i, f i) = ∏ i, ψ (f i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i, f i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

private theorem paired_char (d : Fˣ) (r : F) (c : Cuts n) (hc : c.last ≤ m + 1)
    (hr : c.last ≤ m ∨ r ≠ 0) (ψ : AddChar F ℂ)
    (a : ∀ b, ↥(upperUnipotent (c.width b) F)) :
    ψ (total (paired m d r c (fun b => (a b).val))) =
      ∏ b, (entrywiseCharacter ψ (c.width b) (a b) : ℂ) := by
  rw [total_paired d r c hc hr]
  simp only [char_sum, entrywiseCharacter_apply, apply_ite ψ, AddChar.map_zero_eq_one]

end Read

/-! ## The shifted residual factor -/

private theorem shift_pos (c : Cuts m) (i : Index (m - c.last)) :
    position m (c.shift i) = c.last + position (m - c.last) i := by
  have := SplitBC.last_le c
  rcases i with (_ | i) | (_ | i) <;> simp [shift, position] <;> omega

private theorem shift_inj (c : Cuts m) : Function.Injective c.shift := by
  intro i j h
  have he := congrArg (position m) h
  rw [shift_pos, shift_pos] at he
  exact Comparison.coord_injective _ (Fin.ext (Nat.add_left_cancel he))

private theorem shift_first (c : Cuts m) {k : ℕ} (hk : k ≤ m - c.last) :
    c.shift (first (m - c.last) k) = first m (c.last + k) := by
  have := SplitBC.last_le c
  apply Comparison.coord_injective m
  apply Fin.ext
  rw [Comparison.coord_val, Comparison.coord_val, shift_pos, pos_first hk, pos_first (by omega)]

private theorem off_shift (c : Cuts m) {k : ℕ} (hk : k < c.last) :
    first m k ∉ Set.range c.shift := by
  rintro ⟨i, he⟩
  have h := congrArg (position m) he
  rw [shift_pos, pos_first (hk.trans_le (SplitBC.last_le c)).le] at h
  omega

variable [NeZero (2 : F)]

private def rest (c : Cuts m) (h : points (m - c.last) d) (y : Index m) : Space m F :=
  ∑ i : Index (m - c.last), Pi.single (c.shift i)
    (((Comparison.specialEquiv _ d).symm h).val.val ((Pi.single y 1 : Space m F) ∘ c.shift) i)

private theorem rest_off_col (c : Cuts m) (h : points (m - c.last) d) {y : Index m}
    (hy : y ∉ Set.range c.shift) : rest c h y = 0 := by
  have he : (Pi.single y 1 : Space m F) ∘ c.shift = 0 := by
    funext i
    simp [show c.shift i ≠ y from fun e => hy ⟨i, e⟩]
  simp [rest, he]

private theorem rest_off_row (c : Cuts m) (h : points (m - c.last) d) (y : Index m)
    {x : Index m} (hx : x ∉ Set.range c.shift) : rest c h y x = 0 := by
  rw [rest, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun e => hx ⟨i, e.symm⟩) _

private theorem rest_shift (c : Cuts m) (h : points (m - c.last) d)
    (y x : Index (m - c.last)) : rest c h (c.shift y) (c.shift x) = cols h y x := by
  have he : (Pi.single (c.shift y) 1 : Space m F) ∘ c.shift = Pi.single y 1 := by
    funext i
    simp [Pi.single_apply, (shift_inj c).eq_iff]
  rw [rest, Finset.sum_apply, Fintype.sum_eq_single x, Pi.single_eq_same, he]
  · rw [← special_cols, MulEquiv.apply_symm_apply]
  · intro i hi
    exact Pi.single_eq_of_ne ((shift_inj c).ne hi.symm) _

private theorem rest_upper (c : Cuts m) (h : points (m - c.last) d) :
    (∀ y x, position m y ≤ position m x → rest c h y x = rest c (1 : points _ d) y x) ↔
      h ∈ unipotent (m - c.last) d := by
  rw [mem_iff]
  constructor
  · intro hu y x hxy
    rw [← rest_shift c, ← rest_shift c]
    exact hu _ _ (by rw [shift_pos, shift_pos]; exact Nat.add_le_add_left hxy _)
  · intro hu y x hxy
    by_cases hy : y ∈ Set.range c.shift
    · by_cases hx : x ∈ Set.range c.shift
      · obtain ⟨j, rfl⟩ := hy
        obtain ⟨i, rfl⟩ := hx
        rw [shift_pos, shift_pos] at hxy
        rw [rest_shift, rest_shift]
        exact hu _ _ (Nat.le_of_add_le_add_left hxy)
      · rw [rest_off_row c h y hx, rest_off_row c _ y hx]
    · rw [rest_off_col c h hy, rest_off_col c _ hy]

private theorem total_rest (c : Cuts m) (h : points (m - c.last) d) :
    total (rest c h) = total (cols h) := by
  let f : Fin (m - c.last) → Fin m := fun i => ⟨c.last + i.val, by omega⟩
  have hf : Function.Injective f := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  unfold total
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) (fun i => ?_)
  · have hi' : i.val < c.last := by
      by_contra! hle
      exact hi ⟨⟨i.val - c.last, by omega⟩, Fin.ext (Nat.add_sub_of_le hle)⟩
    exact rest_off_row c h _ (off_shift c hi')
  · change _ = rest c h (first m (c.last + i.val + 1)) (first m (c.last + i.val))
    rw [Nat.add_assoc, ← shift_first c i.isLt, ← shift_first c i.isLt.le, rest_shift]

/-! ## Pullback along the two types of chart -/

private theorem blocks (c : Cuts m) (ψ : AddChar F ℂ)
    (e : c.Blocks F × points (m - c.last) d →* points m d)
    (he : ∀ a h, cols (e (a, h)) = paired m d 0 c a + rest c h) :
    IsBlockDatum c ψ (unipotent m d) (whittaker m d ψ)
      (unipotent (m - c.last) d) (whittaker (m - c.last) d ψ) (fun a h => e (a, h)) := by
  have hc := SplitBC.last_le c
  have hone : cols (1 : points m d) = paired m d 0 c 1 + rest c (1 : points _ d) :=
    (congrArg cols (map_one e).symm).trans (he _ _)
  constructor
  · intro a h
    have hu (ha : ∀ b, a b ∈ upperUnipotent (c.width b) F) :
        e (a, h) ∈ unipotent m d ↔ h ∈ unipotent (m - c.last) d := by
      rw [mem_iff, he, hone, ← rest_upper c]
      refine forall_congr' fun y => forall_congr' fun x => forall_congr' fun hxy => ?_
      simp only [Pi.add_apply, paired_upper d 0 c (Nat.le_succ_of_le hc) a ha y x hxy,
        add_right_inj]
    refine ⟨fun hg => ?_, fun H => (hu H.1).mpr H.2⟩
    have ha := recover 0 c (Nat.le_succ_of_le hc) (.inl hc) a hg (by
      intro k hk
      rw [he, Pi.add_apply, rest_off_col c h (off_shift c hk), add_zero])
    exact ⟨ha, (hu ha).mp hg⟩
  · intro a h hg
    apply Units.ext
    rw [char_val, Units.val_mul, Units.coe_prod, char_val]
    change ψ (total (cols (e (_, h.val)))) = _
    rw [he]
    have ht (X Y : Index m → Space m F) : total (X + Y) = total X + total Y := by
      simp only [total, Pi.add_apply, Finset.sum_add_distrib]
    rw [ht, total_rest, AddChar.map_add_eq_mul,
      paired_char d 0 c (Nat.le_succ_of_le hc) (.inl hc) ψ a]

private theorem wing (c : Cuts m) (r : {r : F // r ^ 2 = d.val}) (ψ : AddChar F ℂ)
    (e : c.finish.Blocks F →* points m d)
    (he : ∀ a, cols (e a) = paired m d r.val c.finish a) :
    IsWingDatum c ψ (unipotent m d) (whittaker m d ψ) e := by
  have hc := SplitBC.last_le c.finish
  have hr : c.finish.last ≤ m ∨ r.val ≠ 0 := .inr (wing_ne_zero r)
  constructor
  · intro a
    refine ⟨fun hg => recover r.val c.finish hc hr a hg (fun _ _ => congrFun (he a) _), ?_⟩
    intro ha
    rw [mem_iff, he, ← map_one e, he]
    exact paired_upper d r.val c.finish hc a ha
  · intro a hg
    apply Units.ext
    rw [char_val, Units.coe_prod]
    change ψ (total (cols (e _))) = _
    rw [he]
    exact paired_char d r.val c.finish hc hr ψ a

end EvenRestriction

open EvenRestriction

/-- Reflection invariance and both forms of restriction of the even orthogonal datum. -/
theorem evenWhittakerRestriction : EvenWhittakerRestrictionStatement.{u} := by
  intro p _ K m d ψ
  refine ⟨reflection m d ψ, ?_, ?_⟩
  · intro s _ e he
    refine blocks s.cuts ψ ((standardParabolic K s).M.subtype.comp e.toMonoidHom) ?_
    intro a h
    obtain ⟨h, rfl⟩ := (Comparison.specialEquiv _ d).surjective h
    funext y x
    rw [Pi.add_apply, Pi.add_apply, rest, MulEquiv.symm_apply_apply]
    exact he a h x y
  · intro c r e he
    let s : StandardFlag m d := ⟨c, some r⟩
    refine wing c r ψ ((standardParabolic K s).M.subtype.comp e.toMonoidHom) ?_
    intro a
    funext y x
    exact he a x y

end Langlands.Endoscopy.Tempered
