import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.SplitBCRootProof
import Langlands.Endoscopy.Classical.SplitBCTorusProof

/-! # Split central cocharacters and rational transport in split types B and C -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.BC

open EvenOrthogonal (Cuts)
open SplitBC (Family points standardParabolic gram rootVector rootMatrix Mat Index)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  _root_.Matrix

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) {n : ℕ}
attribute [local instance] SplitBC.padic_charZero

section Roots

variable (K : Type u) [Field K]

private theorem gram_square : gram b n K * gram b n K = if b = .sp then -1 else 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · cases b with
    | oddSO => simp [gram, Matrix.one_apply, eq_comm]
    | sp =>
      have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
        have h : i.val < 2 * n := i.isLt
        change n ≤ 2 * n - (i.val + 1) ↔ ¬ n ≤ i.val
        omega
      by_cases hij : j = i
      · subst j
        by_cases h : n ≤ i.val <;> simp [gram, hi, h, -Fin.val_rev]
      · simp [gram, hij, Ne.symm hij]
  · intro k _ h
    simp [gram, h]
  · simp

variable [CharZero K]

private theorem transpose_isometry (i : Fin n) (x : K) :
    rootMatrix b i x * gram b n K * (rootMatrix b i x)ᵀ = gram b n K := by
  have e := congrArg (fun M => gram b n K * M * gram b n K)
    (SplitBC.rootMatrix_transpose_gram b i x)
  rw [Matrix.mul_assoc (gram b n K) ((rootMatrix b i x)ᵀ * _), Matrix.mul_assoc,
    gram_square, ← Matrix.mul_assoc (gram b n K) (gram b n K), gram_square] at e
  have h : gram b n K * (rootMatrix b i x)ᵀ = rootMatrix b i (-x) * gram b n K := by
    split at e <;> simpa using e
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← SplitBC.rootMatrix_add, add_neg_cancel,
    SplitBC.rootMatrix_zero, one_mul]

private theorem point_of_isometry {M : Mat b n K}
    (h : Mᵀ * gram b n K * M = gram b n K) (hd : M.det = 1) :
    ∃ g : points b n K, g.val.val = M := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hd]; exact one_ne_zero)
  refine ⟨⟨g, h, ?_⟩, rfl⟩
  split
  · exact Units.ext hd
  · exact Subgroup.mem_top _

private theorem root_product (i : Fin n) (x : K) :
    ∃ g : points b n K, g.val.val =
      rootMatrix b i 1 * (rootMatrix b i x)ᵀ * rootMatrix b i 1 := by
  obtain ⟨g, hg⟩ := point_of_isometry b K (SplitBC.rootMatrix_isometry b i 1)
    (SplitBC.rootMatrix_det b i 1)
  obtain ⟨f, hf⟩ := point_of_isometry b K (M := (rootMatrix b i x)ᵀ)
    (by rw [Matrix.transpose_transpose]; exact transpose_isometry b K i x)
    (by rw [Matrix.det_transpose, SplitBC.rootMatrix_det])
  exact ⟨g * f * g, congrArg₂ (· * ·) (congrArg₂ (· * ·) hg hf) hg⟩

private theorem pinned_root (i : Fin n) (x : K) :
    let X := rootVector b K i
    let Y := -(x • Xᵀ)
    let u := fun Z : Mat b n K => 1 + Z + (2 : K)⁻¹ • (Z * Z)
    ∃ g : points b n K, g.val.val = u X * u Y * u X := by
  dsimp only
  obtain ⟨g, hg⟩ := root_product b K i (-x)
  refine ⟨g, ?_⟩
  rw [hg, SplitBC.rootMatrix_expansion, SplitBC.rootMatrix_expansion]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_neg, one_smul, neg_smul, neg_mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_eq_mul_inv, sq, one_mul]
  rw [mul_comm (x * x) (2 : K)⁻¹]

end Roots

private theorem pinned_point (s : Simple (kind b) n) :
    ∃ g : points b n F.Carrier, (frame F b n).read g = s.pinned F.Carrier := by
  cases s with
  | adjacent i j hij =>
    have h : SplitBC.nextCol b i = SplitBC.row b j := Fin.ext hij
    have h' : i.val + 1 ≠ n := by omega
    have H := pinned_root b F.Carrier i 1
    simp only [SplitBC.rootVector, h, h', and_false, ite_false, one_smul] at H
    cases b <;> exact H
  | terminal i hi _ =>
    cases b with
    | sp =>
      have h : SplitBC.nextCol .sp i = (SplitBC.row .sp i).rev := by
        apply Fin.ext
        simp only [Fin.val_rev, SplitBC.size, SplitBC.nextCol, SplitBC.row]
        omega
      have H := pinned_root .sp F.Carrier i 1
      simp only [SplitBC.rootVector, h, hi, and_self, ite_true, sub_zero, one_smul] at H
      exact H
    | oddSO =>
      have h : SplitBC.nextCol .oddSO i = (⟨n, by simp [SplitBC.size]; omega⟩ : Index .oddSO n) :=
        Fin.ext hi
      have h' : (SplitBC.nextCol .oddSO i).rev = SplitBC.nextCol .oddSO i := by
        apply Fin.ext
        simp only [Fin.val_rev, SplitBC.size, SplitBC.nextCol]
        omega
      have H := pinned_root .oddSO F.Carrier i 2
      simp only [SplitBC.rootVector, reduceCtorEq, false_and, ite_false, h'] at H
      rw [h] at H
      exact H
  | fork i j h hj hk => cases b <;> cases hk

/-- Every signed permutation has its prescribed matrix in the rational group. -/
theorem matrix_point (a : Signed n) :
    ∃ g : points b n F.Carrier, (frame F b n).read g = matrix (kind b) F.Carrier a := by
  have hv : a.valid (kind b) := by intro h; cases b <;> cases h
  have hc : componentMatrix F.Carrier (kind b) a = 1 := by cases b <;> rfl
  obtain ⟨⟨L, hL⟩, h⟩ := pinnedMatrix.{u} (kind b) n a hv
  rw [h F.Carrier L hL, hc, mul_one]
  clear hL
  induction L with
  | nil => exact ⟨1, by cases b <;> rfl⟩
  | cons s L ih =>
    obtain ⟨g, hg⟩ := pinned_point F b s
    obtain ⟨f, hf⟩ := ih
    refine ⟨g * f, ?_⟩
    rw [List.map_cons, List.prod_cons, ← hg, ← hf]
    cases b <;> rfl

section Diagonals

variable {k : Kind} {K : Type u} [Field K]

private theorem exponent_row (hk : k ≠ .linear) (a : Signed n) (x : Lattice n)
    (j : Coord k n) : exponent k (a.act x) (row k a j) = exponent k x j := by
  rcases coord_cases k j with ⟨i, rfl⟩ | ⟨_, i, rfl⟩ | ⟨h₁, h₂⟩
  · cases h : a.flip i <;> simp [row_left, exponent_left, exponent_rev_left k hk, h, Signed.act]
  · cases h : a.flip i <;>
      simp [row_rev_left k hk, exponent_left, exponent_rev_left k hk, h, Signed.act]
  · rw [row_middle k a j h₁ h₂, exponent_middle k _ j h₁ h₂, exponent_middle k _ j h₁ h₂]

private theorem semiconj_torus (hk : k ≠ .linear) (a : Signed n) (x : Lattice n) (t : Kˣ) :
    matrix k K a * torus k K x t = torus k K (a.act x) t * matrix k K a := by
  ext i j
  rw [torus, torus, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : row k a j = i
  · subst i
    rw [exponent_row hk, mul_comm]
  · simp [matrix, h]

variable [CharZero K]

private theorem two_zpow_injective : Function.Injective fun i : ℤ => (2 : K) ^ i := by
  intro i j h
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
  apply Rat.cast_injective (α := K)
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using h

private theorem torus_two_injective :
    Function.Injective fun x : Lattice n => torus k K x (Units.mk0 2 two_ne_zero) := by
  intro x y h
  ext i
  have e := congrArg (fun M : Square k n K => M (left k i) (left k i)) h
  apply two_zpow_injective (K := K)
  simpa only [torus, Matrix.diagonal_apply_eq, exponent_left, Units.val_mk0] using e

private theorem centralizer (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) K) :
    SelfDualBlocks.IsBlockDiagonal l M ↔ Commute (Matrix.diagonal fun i => (2 : K) ^ (-l i)) M := by
  constructor
  · intro h
    change _ * M = M * _
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases e : l i = l j
    · rw [e, mul_comm]
    · rw [h i j e, mul_zero, zero_mul]
  · intro h i j hij
    have e := congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) h.eq
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    by_contra he
    rw [mul_comm (M i j)] at e
    exact hij (neg_injective (two_zpow_injective (K := K) (mul_right_cancel₀ he e)))

end Diagonals

private theorem exponent_label {k : Kind} (l : Coord k n → ℤ)
    (h : SelfDualBlocks.IsSelfDual l) (x : Lattice n) (hx : ∀ i, x i = -l (left k i))
    (j : Coord k n) : exponent k x j = -l j := by
  rcases coord_cases k j with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨h₁, h₂⟩
  · rw [exponent_left, hx]
  · rw [exponent_rev_left k hk, hx, h]
  · have hj : j.rev = j := by
      apply Fin.ext
      have hd : k.dim n ≤ 2 * n + 1 := by cases k <;> simp only [Kind.dim] <;> omega
      have hv := Fin.val_rev j
      omega
    have hl := h j
    rw [hj] at hl
    rw [exponent_middle k _ j h₁ h₂]
    omega

private theorem mem_level (c : Cuts n) (m : points b n F.Carrier) :
    m ∈ (standardParabolic F c).M ↔
      Commute (torus (kind b) F.Carrier (level b c).level (Units.mk0 2 two_ne_zero))
        ((frame F b n).read m) := by
  change m.val ∈ (SelfDualBlocks.shape (SplitBC.cutLabel b c)).leviSubgroup F.Carrier ↔ _
  rw [SelfDualBlocks.mem_leviSubgroup_iff _ (SplitBC.cutLabel_monotone c), centralizer]
  have h := SplitBC.cutLabel_isSelfDual (b := b) c
  cases b with
  | sp =>
    have e := exponent_label (k := .symplectic) _ h (level .sp c).level (fun _ => rfl)
    simp only [frame, kind, torus, Units.val_mk0, e]
    rfl
  | oddSO =>
    have e := exponent_label (k := .odd) _ h (level .oddSO c).level (fun _ => rfl)
    simp only [frame, kind, torus, Units.val_mk0, e]
    rfl

private theorem commute_of_represents {c : Cuts n} {x : Lattice n}
    {f : F.Carrierˣ →* (standardParabolic (b := b) F c).M}
    (h : (frame F b n).Represents (standardParabolic F c) F.Carrier x f)
    {m : points b n F.Carrier} (hm : m ∈ (standardParabolic F c).M) (t : F.Carrierˣ) :
    Commute (torus (kind b) F.Carrier x t) ((frame F b n).read m) := by
  have hconn : (frame F b n).connected = ⊤ := by cases b <;> rfl
  have he := (h.2.1 t).2 ⟨m, hm⟩ (by rw [hconn]; exact Subgroup.mem_top _)
  have hr : (frame F b n).read (f t : points b n F.Carrier) = torus (kind b) F.Carrier x t :=
    h.1 t
  rw [← hr]
  change _ * _ = _ * _
  have hc := congrArg (fun z : (standardParabolic (b := b) F c).M =>
    (frame F b n).read z.val) he.eq
  cases b <;> exact hc

private theorem read_isUnit (m : points b n F.Carrier) : IsUnit ((frame F b n).read m) := by
  cases b <;> exact m.val.isUnit

private theorem reflection_orthogonal {r y : Lattice n} {a : Signed n}
    (h : ∀ x, ∃ u : ℤ, x - a.act x = u • r ∧ u * dotProduct r r = 2 * dotProduct r x) :
    a.act y = y ↔ dotProduct r y = 0 := by
  obtain ⟨u, he, hu⟩ := h y
  constructor
  · intro hy
    have e := congrArg (fun z => dotProduct z r) he
    simp only [hy, sub_self, zero_dotProduct, smul_dotProduct, smul_eq_mul] at e
    omega
  · intro hy
    rw [hy, mul_zero, mul_eq_zero] at hu
    have hz : u • r = 0 := by
      rcases hu with rfl | hr
      · exact zero_smul _ _
      · rw [dotProduct_self_eq_zero.mp hr, smul_zero]
    exact (sub_eq_zero.mp (he.trans hz)).symm

/-- A diagonal cocharacter central on the actual Levi is orthogonal to its coroots. -/
theorem exhausts (c : Cuts n) :
    (frame F b n).Exhausts (level b c) (standardParabolic F c) F.Carrier := by
  rintro x ⟨f, hf⟩
  refine ⟨by ext i; simp [level, Signed.identity, Signed.act], ?_⟩
  intro r hr
  obtain ⟨hr, hr0⟩ := Finset.mem_filter.mp hr
  obtain ⟨a, _, ha⟩ := Coroot.reflection hr
  have hk : kind b ≠ .linear := by cases b <;> decide
  obtain ⟨g, hg⟩ := matrix_point F b a
  let t : F.Carrierˣ := Units.mk0 2 two_ne_zero
  have hlev : g ∈ (standardParabolic F c).M := by
    apply (mem_level F b c g).mpr
    rw [hg]
    have e := semiconj_torus hk a (level b c).level t
    rw [(reflection_orthogonal ha).mpr hr0] at e
    exact e.symm
  have hc := commute_of_represents F b hf hlev t
  apply (reflection_orthogonal ha).mp
  apply torus_two_injective (K := F.Carrier) (k := kind b)
  apply (read_isUnit F b g).mul_right_cancel
  rw [hg] at hc ⊢
  exact (semiconj_torus hk a x t).symm.trans hc.eq.symm

private theorem dot_inverse (a : Signed n) (x y : Lattice n) :
    dotProduct (a.act x) y = dotProduct x (a.inverse.act y) := by
  unfold dotProduct
  rw [← Equiv.sum_comp a.perm (fun i => a.act x i * y i)]
  apply Finset.sum_congr rfl
  intro i _
  cases h : a.flip i <;> simp [Signed.act, Signed.inverse, h]

private theorem act_inverse (a : Signed n) (x : Lattice n) : a.act (a.inverse.act x) = x := by
  ext i
  cases h : a.flip (a.perm.symm i) <;> simp [Signed.act, Signed.inverse, h]

private theorem relative_levels {c d : Cuts n} {a : Signed n}
    (ha : (level b c).Relative (level b d) a) :
    a.inverse.act (level b d).level ∈ (level b c).splitCenter ∧
    a.act (level b c).level ∈ (level b d).splitCenter := by
  constructor
  · refine ⟨by ext i; simp [level, Signed.identity, Signed.act], ?_⟩
    intro r hr
    have h := ha.act_mem_pos_iff.mpr hr
    rw [← dot_inverse]
    exact (Finset.mem_filter.mp h).2
  · refine ⟨by ext i; simp [level, Signed.identity, Signed.act], ?_⟩
    intro r hr
    rw [← ha.2.2] at hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    have e : a.inverse.act (a.act (level b c).level) = (level b c).level := by
      apply Coroot.act_injective a
      rw [act_inverse]
    rw [dot_inverse, e]
    exact (Finset.mem_filter.mp hs).2

private theorem commute_iff_of_semiconj {R : Type u} [Monoid R]
    {g x y m m' : R} (hg : IsUnit g) (ht : g * x = y * g) (hm : g * m = m' * g) :
    Commute x m ↔ Commute y m' := by
  have e₁ : g * (x * m) = (y * m') * g := by
    rw [← mul_assoc, ht, mul_assoc, hm, mul_assoc]
  have e₂ : g * (m * x) = (m' * y) * g := by
    rw [← mul_assoc, hm, mul_assoc, ht, mul_assoc]
  constructor
  · intro h
    apply hg.mul_right_cancel
    rw [← e₁, ← e₂, h.eq]
  · intro h
    apply hg.mul_left_cancel
    rw [e₁, e₂, h.eq]

private theorem carries {c d : Cuts n}
    (hc : (frame F b n).Realizes (level b c) (standardParabolic F c) F.Carrier)
    (hd : (frame F b n).Realizes (level b d) (standardParabolic F d) F.Carrier)
    {a : Signed n} (ha : (level b c).Relative (level b d) a)
    {g : points b n F.Carrier} (hg : (frame F b n).read g = matrix (kind b) F.Carrier a) :
    Frame.Carries (standardParabolic F c) (standardParabolic (b := b) F d) g := by
  intro m
  let t : F.Carrierˣ := Units.mk0 2 two_ne_zero
  let T := fun x : Lattice n => torus (kind b) F.Carrier x t
  have hk : kind b ≠ .linear := by cases b <;> decide
  have hconj (x : Lattice n) : Commute (T x) ((frame F b n).read m) ↔
      Commute (T (a.act x)) ((frame F b n).read (g * m * g⁻¹)) := by
    apply commute_iff_of_semiconj (read_isUnit F b g)
    · rw [hg]
      exact semiconj_torus hk a x t
    · rw [← hc.1.2.2, ← hc.1.2.2, inv_mul_cancel_right]
  obtain ⟨hx, hy⟩ := relative_levels b ha
  constructor
  · intro hm
    obtain ⟨f, hf⟩ := hc.2.2 ⟨_, hx⟩
    have e := (hconj _).mp (commute_of_represents F b hf hm t)
    change Commute (T (a.act (a.inverse.act (level b d).level))) _ at e
    rw [act_inverse] at e
    exact (mem_level F b d _).mpr e
  · intro hm
    obtain ⟨f, hf⟩ := hd.2.2 ⟨_, hy⟩
    exact (mem_level F b c m).mpr ((hconj _).mpr (commute_of_represents F b hf hm t))

/-- Based relative actions transport the actual rational Levis, using the
central cocharacter realizations for the two flags. -/
theorem transport {c d : Cuts n}
    (hc : (frame F b n).Realizes (level b c) (standardParabolic F c) F.Carrier)
    (hd : (frame F b n).Realizes (level b d) (standardParabolic F d) F.Carrier) :
    (frame F b n).Transport (level b c) (level b d) (standardParabolic F c)
      (standardParabolic F d) := by
  intro a _ ha
  obtain ⟨g, hg⟩ := matrix_point F b a
  have h := carries F b hc hd ha hg
  have hconn : (frame F b n).connected = ⊤ := by cases b <;> rfl
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro m
    rw [hconn, inf_top_eq, inf_top_eq]
    exact h m
  · rw [hconn]
    exact iff_of_true (Subgroup.mem_top _) (by rintro ⟨e, _⟩; cases b <;> cases e)
  · exact iff_of_true h ⟨ha, rfl, by simp [level]⟩

private theorem level_nonneg (c : Cuts n) (i : Fin n) : 0 ≤ (level b c).level i := by
  change 0 ≤ -SplitBC.cutLabel b c (SplitBC.row b i)
  exact neg_nonneg.mpr (le_of_not_gt fun h => i.isLt.not_ge (SplitBC.le_of_cutLabel_pos h))

private theorem level_standard (c : Cuts n) : (level b c).Standard := by
  have hid (x : Lattice n) : (level b c).galois.act x = x := by
    ext i
    simp [level, Signed.identity, Signed.act]
  refine ⟨?_, ?_, hid _⟩
  · intro r hr
    rcases Coroot.positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, _, rfl⟩ |
      ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩ <;>
      simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul]
    · exact sub_nonneg.mpr (neg_le_neg ((SplitBC.cutLabel_monotone c)
        (show SplitBC.row b i ≤ SplitBC.row b j from hij.le)))
    · exact add_nonneg (level_nonneg b c i) (level_nonneg b c j)
    · exact add_nonneg (level_nonneg b c i) (level_nonneg b c i)
    · exact level_nonneg b c i
  · exact Finset.image_congr (g := id) (fun x _ => hid x) |>.trans Finset.image_id

private theorem constant_on_levels {c : Cuts n} {x : Lattice n}
    (hx : x ∈ (level b c).splitCenter) :
    (∀ i j, (level b c).level i = (level b c).level j → x i = x j) ∧
    (∀ i, (level b c).level i = 0 → x i = 0) := by
  have h (r : Lattice n) (hr : r ∈ positive (kind b) n)
      (e : dotProduct r (level b c).level = 0) : dotProduct r x = 0 :=
    hx.2 r (Finset.mem_filter.mpr ⟨hr, e⟩)
  have diff {i j : Fin n} (hij : i < j) (e : (level b c).level i = (level b c).level j) :
      x i = x j := by
    have hr := h (axis i - axis j) (Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩))
    simpa [sub_dotProduct, axis, e, sub_eq_zero] using hr
  constructor
  · intro i j e
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact diff hij e
    · rfl
    · exact (diff hji e.symm).symm
  · intro i e
    cases b with
    | sp =>
      have hr := h (axis i) (Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨rfl, i, rfl⟩))))
      simpa [axis, e] using hr
    | oddSO =>
      have hr := h (axis i + axis i) (Coroot.positive_iff.mpr (.inr (.inr (.inl ⟨rfl, i, rfl⟩))))
      simp only [add_dotProduct, axis, single_dotProduct, one_mul, e] at hr
      omega

private theorem exponent_constant {c : Cuts n} {x : Lattice n}
    (hx : x ∈ (level b c).splitCenter) (i j : Coord (kind b) n)
    (e : exponent (kind b) (level b c).level i = exponent (kind b) (level b c).level j) :
    exponent (kind b) x i = exponent (kind b) x j := by
  obtain ⟨he, hz⟩ := constant_on_levels b hx
  have hp := level_nonneg b c
  have hk : kind b ≠ .linear := by cases b <;> decide
  rcases coord_cases (kind b) i with ⟨i, rfl⟩ | ⟨hi, i, rfl⟩ | ⟨hi, hi'⟩ <;>
    rcases coord_cases (kind b) j with ⟨j, rfl⟩ | ⟨hj, j, rfl⟩ | ⟨hj, hj'⟩ <;>
    try simp only [exponent_left, exponent_rev_left _ hk] at e ⊢
  all_goals
    try rw [exponent_middle _ _ i hi hi'] at e ⊢
    try rw [exponent_middle _ _ j hj hj'] at e ⊢
  all_goals grind

private theorem central_diagonal {c : Cuts n} {x : Lattice n}
    (hx : x ∈ (level b c).splitCenter) (t : F.Carrierˣ) (m : points b n F.Carrier)
    (hm : m ∈ (standardParabolic F c).M) :
    Commute (torus (kind b) F.Carrier x t) ((frame F b n).read m) := by
  have h := (mem_level F b c m).mp hm
  change _ * _ = _ * _
  ext i j
  rw [torus, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : (frame F b n).read m i j = 0
  · simp [h0]
  have e := congrArg (fun A : Square (kind b) n F.Carrier => A i j) h.eq
  simp only [torus, Matrix.diagonal_mul, Matrix.mul_diagonal, Units.val_mk0] at e
  rw [mul_comm ((frame F b n).read m i j)] at e
  have he := two_zpow_injective (K := F.Carrier) (mul_right_cancel₀ h0 e)
  rw [exponent_constant b hx i j he, mul_comm]

private theorem diagonal_read (x : Lattice n) (t : F.Carrierˣ)
    (g : points b n F.Carrier) (hg : g.val = SplitBC.diagonal b (fun i => t ^ x i)) :
    (frame F b n).read g = torus (kind b) F.Carrier x t := by
  have e : g.val.val = Matrix.diagonal (fun j =>
      (SplitBC.weight b j (fun i => t ^ x i)).val) := by rw [hg]; rfl
  cases b <;> rw [show (frame F _ n).read g = g.val.val from rfl, e, torus] <;>
    congr 1 <;> funext j <;> unfold SplitBC.weight exponent <;>
    split_ifs <;> simp [Units.val_zpow_eq_zpow_val, -Fin.val_rev]
  all_goals first | rfl | contradiction

/-- All split central cocharacters are realized in the rational Levi. -/
theorem realizes (c : Cuts n) :
    (frame F b n).Realizes (level b c) (standardParabolic F c) F.Carrier := by
  have hfaith : (frame F b n).Faithful := by
    cases b <;> exact ⟨fun _ _ h => Subtype.ext (Units.ext h), rfl, fun _ _ => rfl⟩
  refine ⟨hfaith, level_standard b c, ?_⟩
  rintro ⟨x, hx⟩
  let z : F.Carrierˣ →* (Fin n → F.Carrierˣ) :=
    { toFun := fun t i => t ^ x i
      map_one' := by ext i; simp
      map_mul' := by intro a d; funext i; exact mul_zpow _ _ _ }
  let f := ((SplitBC.diagonal b).comp z).codRestrict (points b n F.Carrier)
    (fun t => (SplitBC.torusStatement F.Carrier b n).2.1 (z t))
  have hf (t) : (frame F b n).read (f t) = torus (kind b) F.Carrier x t :=
    diagonal_read F b x t (f t) rfl
  have hm (t) : f t ∈ (standardParabolic F c).M := by
    rw [mem_level, hf]
    exact Matrix.commute_diagonal _ _
  let u := f.codRestrict (standardParabolic F c).M hm
  have hc (t) (m : (standardParabolic (b := b) F c).M) : Commute (u t) m := by
    apply Subtype.ext
    apply hfaith.1
    change (frame F b n).read (f t * m.val) = (frame F b n).read (m.val * f t)
    rw [hfaith.2.2, hfaith.2.2, hf]
    exact (central_diagonal F b hx t m.val m.property).eq
  refine ⟨u, fun t => hf t, fun t => ⟨?_, fun m _ => hc t m⟩, ?_⟩
  · cases b <;> exact Subgroup.mem_top _
  · exact Subgroup.mem_center_iff.mpr (fun m => (hc (-1) m).eq.symm)

/-- The central lattices and based rational transport for split B and C. -/
theorem geometry : GeometryStatement.{u} := by
  intro p hp F b n c
  exact ⟨realizes F b c, exhausts F b c, fun d => transport F b (realizes F b c) (realizes F b d)⟩

end Langlands.Endoscopy.ClassicalTits.BC
