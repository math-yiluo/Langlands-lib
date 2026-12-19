import Langlands.Endoscopy.Classical.SplitBC
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolic
import Langlands.Endoscopy.Classical.SelfDualWeyl

/-! # Standard parabolic subgroups and long Weyl representatives of split `Sp_{2n}` and `SO_{2n+1}`

For the matrix models `SplitBC.points b n F` of AGIKMS §§1.2 and A.3 and a set of cuts
`0 < e₁ < ⋯ < e_r ≤ n`, the flag `V_{e₁} ⊂ ⋯ ⊂ V_{e_r}` of initial coordinate spaces has
coordinate labels `-r, …, -1` on the blocks `[e_{i-1}, e_i)`, label `0` on the middle block
`[e_r, N - e_r)` and the opposite labels on the reversed blocks. The group is the fixed
point group of `g ↦ J⁻¹ (gᵀ)⁻¹ J` (cut by the determinant for odd orthogonal groups), so
`SelfDualBlocks.IsFormGroup` applies. The long representative is the monomial matrix along
the permutation of `w₀ w₀^M` with explicit signs and powers of `2`.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks
open scoped _root_.Matrix

universe u

variable {b : Family} {n : ℕ}

theorem two_mul_le_size (b : Family) (n : ℕ) : 2 * n ≤ size b n := by
  cases b <;> simp [size]

theorem last_le (c : EvenOrthogonal.Cuts n) : c.last ≤ n :=
  Finset.sup_le fun k hk => (c.bounds k hk).2

variable (b)

/-- The block label of a coordinate for the flag with cuts `c`. -/
def cutLabel (c : EvenOrthogonal.Cuts n) (x : Index b n) : ℤ :=
  if (x : ℕ) < c.last then ((c.ends.filter (· ≤ (x : ℕ))).card : ℤ) - c.ends.card
  else if (x.rev : ℕ) < c.last then
    (c.ends.card : ℤ) - (c.ends.filter (· ≤ (x.rev : ℕ))).card
  else 0

variable {b}

theorem cutLabel_monotone (c : EvenOrthogonal.Cuts n) : Monotone (cutLabel b c) := by
  intro x y hxy
  have hxy' : (x : ℕ) ≤ y := hxy
  have hN := two_mul_le_size b n
  have hl := last_le c
  have hrx := Fin.val_rev x
  have hry := Fin.val_rev y
  have hx := x.isLt
  have hy := y.isLt
  have h1 : ∀ a a' : ℕ, a ≤ a' →
      (c.ends.filter (· ≤ a)).card ≤ (c.ends.filter (· ≤ a')).card := fun a a' h =>
    Finset.card_le_card fun e he => by
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.trans h⟩
  have h2 : ∀ a : ℕ, (c.ends.filter (· ≤ a)).card ≤ c.ends.card := fun a =>
    Finset.card_filter_le _ _
  have := h1 x y hxy'
  have := h1 y.rev x.rev (by omega)
  have := h2 x
  have := h2 y
  have := h2 x.rev
  have := h2 y.rev
  unfold cutLabel
  split_ifs <;> omega

theorem cutLabel_isSelfDual (c : EvenOrthogonal.Cuts n) : IsSelfDual (cutLabel b c) := by
  intro x
  have hN := two_mul_le_size b n
  have hl := last_le c
  have hrx := Fin.val_rev x
  have hx := x.isLt
  unfold cutLabel
  rw [Fin.rev_rev]
  split_ifs <;> omega

theorem lt_last_of_cutLabel_neg {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : cutLabel b c x < 0) : (x : ℕ) < c.last := by
  unfold cutLabel at h
  split_ifs at h with h₁ h₂
  · exact h₁
  · have := Finset.card_filter_le c.ends (· ≤ (x.rev : ℕ))
    omega
  · exact absurd h (lt_irrefl 0)

theorem rev_lt_last_of_cutLabel_pos {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : 0 < cutLabel b c x) : (x.rev : ℕ) < c.last := by
  have h' : cutLabel b c x.rev < 0 := by
    rw [cutLabel_isSelfDual c x]
    omega
  exact lt_last_of_cutLabel_neg h'

theorem lt_of_cutLabel_neg {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : cutLabel b c x < 0) : (x : ℕ) < n :=
  (lt_last_of_cutLabel_neg h).trans_le (last_le c)

theorem le_of_cutLabel_pos {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : 0 < cutLabel b c x) : n ≤ (x : ℕ) := by
  have h₁ := (rev_lt_last_of_cutLabel_pos h).trans_le (last_le c)
  have := Fin.val_rev x
  have := x.isLt
  have := two_mul_le_size b n
  omega

/-! ### The form -/

variable (b n) (F : Type u) [Field F]

/-- The entry of `gram b n F` at `(x, rev x)`. -/
def gramSign (x : Index b n) : Fˣ := if b = .sp ∧ n ≤ x.val then -1 else 1

/-- The Gram matrix of A.3 as an invertible matrix. -/
def gramUnit : GeneralLinear (size b n) F :=
  monomial Fin.revPerm fun y => gramSign b n F y.rev

/-- The determinant condition of `points`: none for `Sp`, determinant one for odd `SO`. -/
def detCut : Subgroup (GeneralLinear (size b n) F) :=
  if b = .oddSO then determinant.ker else ⊤

variable {b n F}

theorem gram_eq :
    gram b n F = Matrix.of fun x y => if y = x.rev then (gramSign b n F x : F) else 0 := by
  ext x y
  simp only [gram, gramSign, Matrix.of_apply]
  split_ifs <;> simp_all

theorem coe_gramUnit : (gramUnit b n F : Matrix (Index b n) (Index b n) F) = gram b n F := by
  rw [gram_eq]
  ext x y
  rw [gramUnit, monomial_apply, Matrix.of_apply, Fin.revPerm_apply]
  by_cases h : y = x.rev
  · subst h
    rw [ite_eq_left (Fin.rev_rev x).symm, ite_eq_left rfl, Fin.rev_rev]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', Fin.rev_rev])]

theorem gramSign_of_lt {x : Index b n} (h : (x : ℕ) < n) : gramSign b n F x = 1 := by
  rw [gramSign, ite_eq_right fun h' => absurd h'.2 (by omega)]

theorem gramSign_of_le {x : Index b n} (h : n ≤ (x : ℕ)) :
    gramSign b n F x = if b = .sp then -1 else 1 := by
  rw [gramSign]
  by_cases hb : b = .sp
  · rw [ite_eq_left ⟨hb, h⟩, ite_eq_left hb]
  · rw [ite_eq_right fun h' => hb h'.1, ite_eq_right hb]

theorem mem_points_iff (g : GeneralLinear (size b n) F) :
    g ∈ points b n F ↔ SelfDualBlocks.twist (gramUnit b n F) g = g ∧ g ∈ detCut b n F := by
  rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, twist_eq_self_iff, coe_gramUnit]
  rfl

theorem unipotentSubgroup_le_detCut {lab : Index b n → ℤ} (hlab : Monotone lab) :
    (shape lab).unipotentSubgroup F ≤ detCut b n F := by
  intro g hg
  unfold detCut
  split_ifs
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_eq_one_of_mem_unipotentSubgroup F hlab hg]
    rfl
  · trivial

theorem oppositeUnipotentSubgroup_le_detCut {lab : Index b n → ℤ} (hlab : Monotone lab) :
    (shape lab).oppositeUnipotentSubgroup F ≤ detCut b n F := by
  intro g hg
  unfold detCut
  split_ifs
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,
      det_eq_one_of_mem_oppositeUnipotentSubgroup F hlab hg]
    rfl
  · trivial

omit [Field F] in
/-- The unipotent radical of a monotone label shape consists of upper unipotent matrices. -/
theorem unipotentSubgroup_le_upperUnipotent [CommRing F] {N : ℕ} {lab : Fin N → ℤ}
    (hlab : Monotone lab) : (shape lab).unipotentSubgroup F ≤ upperUnipotent N F := by
  intro g hg
  rw [mem_unipotentSubgroup_iff F hlab] at hg
  obtain ⟨hU, hD⟩ := hg
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rcases (hlab hji.le).lt_or_eq with h | h
    · exact hU i j h
    · rw [hD i j h.symm]
      exact Matrix.one_apply_ne (ne_of_gt hji)
  · rw [hD i i rfl, Matrix.one_apply_eq]

/-- The points of `Sp_{2n}` or `SO_{2n+1}` form the fixed point group of the label shape of
any flag of cuts. -/
theorem isFormGroup (c : EvenOrthogonal.Cuts n) :
    IsFormGroup (cutLabel b c) (gramUnit b n F) (points b n F) (detCut b n F) where
  monotone := cutLabel_monotone c
  reversing := monomial_isReversing _ _ fun y => cutLabel_isSelfDual c y
  mem_iff := mem_points_iff
  unipotent_le := unipotentSubgroup_le_detCut (cutLabel_monotone c)
  opposite_le := oppositeUnipotentSubgroup_le_detCut (cutLabel_monotone c)

/-! ### The long representative -/

variable (b F) [NeZero (2 : F)]

/-- The scaling of the pinning: `1` for `Sp_{2n}` and `2` for `SO_{2n+1}`. -/
def pinScale : Fˣ := if b = .sp then 1 else Units.mk0 2 two_ne_zero

/-- The sign `ε` of the long representative: `1` for `Sp_{2n}` and `-1` for `SO_{2n+1}`. -/
def pinSign : Fˣ := if b = .sp then 1 else -1

/-- The coefficients of the long representative `w₀ w₀^M` for the cuts `c`. -/
def longCoeff (c : EvenOrthogonal.Cuts n) (y : Index b n) : Fˣ :=
  if cutLabel b c y < 0 then
    (-1) ^ (n + y - blockStart (cutLabel b c) y) * pinScale b F
  else if 0 < cutLabel b c y then
    pinSign b F * (-1) ^ (n + y + size b n + blockStart (cutLabel b c) y.rev) *
      (pinScale b F)⁻¹
  else (-1) ^ (Finset.univ.filter fun x => cutLabel b c x < 0).card

/-- The diagonal matrix with entry `pinScale` at the last `n` coordinates and `1` elsewhere.
Its conjugate of the integral matrices is the stabilizer of the lattice
`𝒪ⁿ ⊕ 𝒪 ⊕ (κ𝒪)ⁿ` (without the middle summand for `Sp_{2n}`). -/
def latticeScale : GeneralLinear (size b n) F :=
  monomial (Equiv.refl _) fun y => if n < (y : ℕ) then pinScale b F else 1

/-- The permutation of `w₀ w₀^M` for the cuts `c`. -/
abbrev longPermOf (c : EvenOrthogonal.Cuts n) : Equiv.Perm (Index b n) :=
  longPerm (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c)

/-- The long representative of `w₀ w₀^M` for the cuts `c`, as a monomial matrix. -/
def long (c : EvenOrthogonal.Cuts n) : GeneralLinear (size b n) F :=
  monomial (longPermOf b c) (longCoeff b F c)

variable {b F}

theorem long_isReversing (c : EvenOrthogonal.Cuts n) :
    IsReversing (cutLabel b c) (long b F c) :=
  monomial_isReversing _ _ (lab_longPerm _ _)

theorem longCoeff_mul_rev (c : EvenOrthogonal.Cuts n) (y : Index b n)
    (hy : cutLabel b c y ≠ 0) :
    (longCoeff b F c y : F) * longCoeff b F c y.rev = -(pinSign b F : F) := by
  have hk : (pinScale b F : F) ≠ 0 := Units.ne_zero _
  have hrv := Fin.val_rev y
  have hyN := y.isLt
  rcases lt_or_gt_of_ne hy with h | h
  · have h' : 0 < cutLabel b c y.rev := by rw [cutLabel_isSelfDual c y]; omega
    have hs := blockStart_le (cutLabel_monotone c) y
    rw [longCoeff, ite_eq_left h, longCoeff, ite_eq_right (not_lt.mpr h'.le), ite_eq_left h',
      Fin.rev_rev]
    push_cast
    have hp : (-1 : F) ^ (n + y - blockStart (cutLabel b c) y) *
        (-1) ^ (n + y.rev + size b n + blockStart (cutLabel b c) y) = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨n + size b n - 1, by omega⟩
    calc _ = (pinSign b F : F) * ((-1 : F) ^ (n + y - blockStart (cutLabel b c) y) *
          (-1) ^ (n + y.rev + size b n + blockStart (cutLabel b c) y)) *
          ((pinScale b F : F) * (pinScale b F : F)⁻¹) := by ring
      _ = _ := by rw [hp, mul_inv_cancel₀ hk]; ring
  · have h' : cutLabel b c y.rev < 0 := by rw [cutLabel_isSelfDual c y]; omega
    have hs := blockStart_le (cutLabel_monotone c) y.rev
    rw [longCoeff, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, longCoeff, ite_eq_left h']
    push_cast
    have hp : (-1 : F) ^ (n + y + size b n + blockStart (cutLabel b c) y.rev) *
        (-1) ^ (n + y.rev - blockStart (cutLabel b c) y.rev) = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨n + size b n - 1, by omega⟩
    calc _ = (pinSign b F : F) * ((-1 : F) ^ (n + y + size b n +
          blockStart (cutLabel b c) y.rev) *
          (-1) ^ (n + y.rev - blockStart (cutLabel b c) y.rev)) *
          ((pinScale b F : F)⁻¹ * (pinScale b F : F)) := by ring
      _ = _ := by rw [hp, inv_mul_cancel₀ hk]; ring

theorem longCoeff_form (c : EvenOrthogonal.Cuts n) (y : Index b n) :
    (longCoeff b F c y : F) * longCoeff b F c y.rev *
        (gramSign b n F (longPermOf b c y) : F) = gramSign b n F y := by
  have hσ : cutLabel b c (longPermOf b c y) = -cutLabel b c y := lab_longPerm _ _ y
  rcases lt_trichotomy (cutLabel b c y) 0 with h | h | h
  · rw [longCoeff_mul_rev c y h.ne, gramSign_of_lt (lt_of_cutLabel_neg h),
      gramSign_of_le (le_of_cutLabel_pos (show 0 < cutLabel b c (longPermOf b c y) by omega))]
    unfold pinSign
    split_ifs <;> simp
  · have h' : cutLabel b c y.rev = 0 := by rw [cutLabel_isSelfDual c y, h, neg_zero]
    rw [(longPerm_eq_self_iff _ _ y).mpr h, longCoeff, ite_eq_right (by omega),
      ite_eq_right (by omega), longCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [longCoeff_mul_rev c y h.ne', gramSign_of_le (le_of_cutLabel_pos h),
      gramSign_of_lt (lt_of_cutLabel_neg (show cutLabel b c (longPermOf b c y) < 0 by omega))]
    unfold pinSign
    split_ifs <;> simp

theorem long_mem_ofForm (c : EvenOrthogonal.Cuts n) :
    long b F c ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F) := by
  rw [UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id, gram_eq]
  exact monomial_transpose_mul_mul _ _ _ (longPerm_rev _ _) (longCoeff_form c)

omit [NeZero (2 : F)] in
/-- Each label block has as many coordinates as its size, so the sum of `size + 1` over a
union of blocks is even. -/
theorem prod_neg_one_pow_blockSize {N : ℕ} {lab : Fin N → ℤ} (hlab : Monotone lab) :
    ∏ y ∈ Finset.univ.filter (fun y => lab y < 0),
      (-1 : F) ^ (blockEnd lab y - blockStart lab y + 1) = 1 := by
  refine Finset.prod_involution (fun y _ => blockReverse lab hlab y) ?_ ?_ ?_ ?_
  · intro y _
    rw [blockStart_congr (lab_blockReverse hlab y), blockEnd_congr (lab_blockReverse hlab y),
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · intro y _ h hy
    apply h
    have hv := congrArg Fin.val hy
    rw [val_blockReverse] at hv
    have := blockStart_le hlab y
    have := lt_blockEnd hlab y
    exact Even.neg_one_pow ⟨y + 1 - blockStart lab y, by omega⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [lab_blockReverse hlab y]
  · intro y _
    exact blockReverse_blockReverse hlab y

omit [NeZero (2 : F)] in
theorem neg_one_pow_congr {a a' : ℕ} (h : a % 2 = a' % 2) : (-1 : F) ^ a = (-1) ^ a' := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem prod_longCoeff_mul (c : EvenOrthogonal.Cuts n) (y : Index b n)
    (h : cutLabel b c y < 0) :
    (longCoeff b F c y : F) * longCoeff b F c (longPermOf b c y) =
      (pinSign b F : F) * (-1) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y) := by
  have hlab := cutLabel_monotone (b := b) c
  have hσ : cutLabel b c (longPermOf b c y) = -cutLabel b c y := lab_longPerm _ _ y
  have h' : 0 < cutLabel b c (longPermOf b c y) := by omega
  have hk : (pinScale b F : F) ≠ 0 := Units.ne_zero _
  have hτ : (longPermOf b c y).rev = blockReverse (cutLabel b c) hlab y := by
    rw [longPerm_apply, Fin.rev_rev]
  have hst : blockStart (cutLabel b c) (longPermOf b c y).rev = blockStart (cutLabel b c) y := by
    rw [hτ]
    exact blockStart_congr (lab_blockReverse hlab y)
  have hv : ((longPermOf b c y : Index b n) : ℕ) =
      size b n - (blockStart (cutLabel b c) y + blockEnd (cutLabel b c) y - 1 - y + 1) := by
    rw [longPerm_apply, Fin.val_rev, val_blockReverse]
  have h1 := blockStart_le hlab y
  have h2 := lt_blockEnd hlab y
  have h3 := blockEnd_le (lab := cutLabel b c) y
  rw [longCoeff, ite_eq_left h, longCoeff, ite_eq_right (not_lt.mpr h'.le), ite_eq_left h', hst]
  push_cast
  have hp : (-1 : F) ^ (n + y - blockStart (cutLabel b c) y) *
      (-1) ^ (n + (longPermOf b c y : ℕ) + size b n + blockStart (cutLabel b c) y) =
      (-1) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by rw [hv]; omega)
  calc _ = (pinSign b F : F) * ((-1 : F) ^ (n + y - blockStart (cutLabel b c) y) *
        (-1) ^ (n + (longPermOf b c y : ℕ) + size b n + blockStart (cutLabel b c) y)) *
        ((pinScale b F : F) * (pinScale b F : F)⁻¹) := by ring
    _ = _ := by rw [hp, mul_inv_cancel₀ hk, mul_one]

/-- The long representative has determinant one. -/
theorem det_long (c : EvenOrthogonal.Cuts n) :
    (long b F c : Matrix (Index b n) (Index b n) F).det = 1 := by
  have hlab := cutLabel_monotone (b := b) c
  have hdual := cutLabel_isSelfDual (b := b) c
  set neg := Finset.univ.filter fun x : Index b n => cutLabel b c x < 0 with hneg
  set pos := Finset.univ.filter fun x : Index b n => 0 < cutLabel b c x with hpos
  set zero := Finset.univ.filter fun x : Index b n => cutLabel b c x = 0 with hzero
  have hcard : neg.card + zero.card + neg.card = size b n := by
    have := card_neg_add_card_zero_add_card_pos (cutLabel b c)
    rwa [← card_neg_eq_card_pos hdual] at this
  have hu : (Finset.univ : Finset (Index b n)) = neg ∪ (pos ∪ zero) := by
    ext x
    simp only [hneg, hpos, hzero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    omega
  have hd1 : Disjoint pos zero := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
  have hd2 : Disjoint neg (pos ∪ zero) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega,
      Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega⟩
  have hposneg : ∏ y ∈ pos, (longCoeff b F c y : F) =
      ∏ y ∈ neg, (longCoeff b F c (longPermOf b c y) : F) :=
    (Finset.prod_equiv (longPermOf b c) (fun i => by
      simp only [hneg, hpos, Finset.mem_filter, Finset.mem_univ, true_and,
        lab_longPerm hlab hdual]
      omega) (fun i _ => rfl)).symm
  have hzero_prod : ∏ y ∈ zero, (longCoeff b F c y : F) =
      ((-1 : F) ^ neg.card) ^ zero.card := by
    calc _ = ∏ _y ∈ zero, (-1 : F) ^ neg.card := Finset.prod_congr rfl fun y hy => by
          simp only [hzero, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [longCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
          push_cast
          rfl
      _ = _ := Finset.prod_const _
  have hneg_prod : ∏ y ∈ neg, ((longCoeff b F c y : F) * longCoeff b F c (longPermOf b c y)) =
      (pinSign b F : F) ^ neg.card *
        ∏ y ∈ neg, (-1 : F) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y) := by
    calc _ = ∏ y ∈ neg, ((pinSign b F : F) *
          (-1 : F) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y)) :=
          Finset.prod_congr rfl fun y hy => by
            simp only [hneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact prod_longCoeff_mul c y hy
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hP : (∏ y ∈ neg, (-1 : F) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y)) *
      (-1) ^ neg.card = 1 := by
    have := prod_neg_one_pow_blockSize (F := F) hlab
    simp only [pow_succ, Finset.prod_mul_distrib, Finset.prod_const] at this
    exact this
  have hprod : ∏ y, (longCoeff b F c y : F) = ((pinSign b F : F) ^ neg.card *
      ∏ y ∈ neg, (-1 : F) ^ (blockEnd (cutLabel b c) y - blockStart (cutLabel b c) y)) *
        ((-1 : F) ^ neg.card) ^ zero.card := by
    rw [hu, Finset.prod_union hd2, Finset.prod_union hd1, hposneg, hzero_prod, ← mul_assoc,
      ← Finset.prod_mul_distrib, hneg_prod]
  have hu2 : ((-1 : F) ^ neg.card) * (-1) ^ neg.card = 1 := by
    rw [← mul_pow]
    norm_num
  rw [long, det_monomial, sign_longPerm, ← hneg, hprod]
  push_cast
  cases b with
  | sp =>
    have hz : zero.card = 2 * (n - neg.card) := by
      simp only [size] at hcard
      omega
    rw [hz, pow_mul, sq, hu2, one_pow]
    simp only [pinSign, ite_true, Units.val_one, one_pow, one_mul, mul_one]
    linear_combination hP
  | oddSO =>
    have hz : zero.card = 2 * (n - neg.card) + 1 := by
      simp only [size] at hcard
      omega
    rw [hz, pow_succ, pow_mul, sq, hu2, one_pow, one_mul]
    simp only [pinSign, reduceCtorEq, ite_false, Units.val_neg, Units.val_one]
    linear_combination ((-1 : F) ^ neg.card * (-1) ^ neg.card) * hP + hu2

/-- The long representative lies in `Sp_{2n}` or `SO_{2n+1}`. -/
theorem long_mem_points (c : EvenOrthogonal.Cuts n) : long b F c ∈ points b n F := by
  refine Subgroup.mem_inf.mpr ⟨long_mem_ofForm c, ?_⟩
  split_ifs
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_long]
    rfl
  · trivial

end Langlands.Endoscopy.SplitBC
