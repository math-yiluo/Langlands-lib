import Langlands.Endoscopy.Classical.TitsBased
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Langlands.Endoscopy.Classical.SplitBCRootProof
import Langlands.Endoscopy.Classical.SplitBCTorusProof

/-! # Rational transporters for split symplectic and odd special orthogonal Levis -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.BC
namespace Transporter

open SplitBC (Family Index points cutLabel cutLabel_isSelfDual cutLabel_monotone)
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints _root_.Matrix

universe u

section Sorting

variable {N : ℕ} {l t : Fin N → ℤ} {P Q : Equiv.Perm (Fin N)}

/-- A map on the coordinates preserves order within each source block. -/
def Ordered (l : Fin N → ℤ) (f : Fin N → Fin N) : Prop :=
  ∀ i j, l i = l j → i < j → f i < f j

/-- Sort the preimages of each target block onto that block. -/
theorem sort (l t : Fin N → ℤ) (P : Equiv.Perm (Fin N))
    (h : ∀ i j, l i = l j ↔ t (P i) = t (P j)) :
    ∃ Q : Equiv.Perm (Fin N), Ordered l Q ∧ ∀ i, t (Q i) = t (P i) := by
  let s (z : ℤ) := Finset.univ.filter fun i => t (P i) = z
  let u (z : ℤ) := Finset.univ.filter fun i => t i = z
  have hc (z : ℤ) : (s z).card = (u z).card := by
    apply Finset.card_bij' (fun i _ => P i) (fun i _ => P.symm i) <;> simp [s, u]
  let e (z : ℤ) := ((s z).orderIsoOfFin (hc z)).symm.trans ((u z).orderIsoOfFin rfl)
  let f (i : Fin N) := (e (t (P i)) ⟨i, by simp [s]⟩).val
  have hf (i : Fin N) : t (f i) = t (P i) :=
    (Finset.mem_filter.mp (e (t (P i)) ⟨i, by simp [s]⟩).property).2
  have ho : Ordered l f := by
    intro i j he hij
    have he' := (h i j).mp he
    dsimp only [f]
    generalize_proofs hi hj
    revert hi
    rw [he']
    intro hi
    exact (e _).strictMono (show (⟨i, hi⟩ : s (t (P j))) < ⟨j, hj⟩ from hij)
  have hi : Function.Injective f := by
    intro i j he
    have eq := (h i j).mpr (by rw [← hf, ← hf, he])
    exact le_antisymm (le_of_not_gt fun h' => (ho j i eq.symm h').ne he.symm)
      (le_of_not_gt fun h' => (ho i j eq h').ne he)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), ho, hf⟩

/-- The increasing bijection is forced on each block. -/
theorem ordered_unique (hp : Ordered l P) (hq : Ordered l Q)
    (h : ∀ i j, l i = l j ↔ t (P i) = t (P j)) (e : ∀ i, t (Q i) = t (P i)) : Q = P := by
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (Q i) (P i) with hlt | he | hlt
    · obtain ⟨j, hj⟩ := P.surjective (Q i)
      have he := (h j i).mpr (by rw [hj, e])
      have hji : j < i := by
        by_contra! hle
        have hle' : P i ≤ P j := hle.eq_or_lt.elim (fun a => by rw [a])
          (fun a => (hp i j he.symm a).le)
        exact (not_lt_of_ge hle') (by rwa [hj])
      exact False.elim (hji.ne (Q.injective ((ih j hji).trans hj)))
    · exact he
    · obtain ⟨j, hj⟩ := Q.surjective (P i)
      have he := (h j i).mpr (by rw [← e j, hj])
      have hji : j < i := by
        by_contra! hle
        have hle' : Q i ≤ Q j := hle.eq_or_lt.elim (fun a => by rw [a])
          (fun a => (hq i j he.symm a).le)
        exact (not_lt_of_ge hle') (by rwa [hj])
      exact False.elim (hji.ne (P.injective ((ih j hji).symm.trans hj)))

theorem ordered_rev (hl : SelfDualBlocks.IsSelfDual l) (ht : SelfDualBlocks.IsSelfDual t)
    (hp : Ordered l P) (h : ∀ i j, l i = l j ↔ t (P i) = t (P j))
    (hr : ∀ i, t (P i.rev) = -t (P i)) : ∀ i, P i.rev = (P i).rev := by
  let Q : Equiv.Perm (Fin N) := Fin.revPerm.trans (P.trans Fin.revPerm)
  have hq : Ordered l Q := by
    intro i j he hij
    exact Fin.rev_lt_rev.mpr (hp j.rev i.rev (by rw [hl j, hl i, he]) (Fin.rev_lt_rev.mpr hij))
  have eq : Q = P := ordered_unique hp hq h fun i => by
    change t (P i.rev).rev = _
    rw [ht _, hr, neg_neg]
  intro i
  have he : (P i.rev).rev = P i := DFunLike.congr_fun eq i
  rw [← he, Fin.rev_rev]

end Sorting

variable {n : ℕ} {k : Kind} {a : Signed n}

theorem valid (hk : k ≠ .linear) (w : Signed n) : w.valid k := fun e => (hk e).elim

theorem id_act (x : Lattice n) : (Signed.identity n).act x = x := by
  ext; simp [Signed.identity, Signed.act]

theorem comp_inv (w : Signed n) : w.inverse.comp w = Signed.identity n := by
  ext <;> simp [Signed.identity, Signed.comp, Signed.inverse]

theorem inv_inv (w : Signed n) : w.inverse.inverse = w := by
  ext <;> simp [Signed.inverse]

theorem inv_act (w : Signed n) (x : Lattice n) : w.inverse.act (w.act x) = x := by
  rw [← Coroot.act_comp, comp_inv, id_act]

theorem inv_row (hk : k ≠ .linear) (w : Signed n) (i : Coord k n) :
    row k w.inverse (row k w i) = i := by
  rw [← row_comp _ (valid hk w), comp_inv]
  rcases coord_cases k i with ⟨x, rfl⟩ | ⟨h, x, rfl⟩ | ⟨h, h'⟩
  · rw [row_left]; rfl
  · rw [row_rev_left _ h]; rfl
  · exact row_middle _ _ _ h h'

def perm (hk : k ≠ .linear) (w : Signed n) : Equiv.Perm (Coord k n) where
  toFun := row k w
  invFun := row k w.inverse
  left_inv := inv_row hk w
  right_inv i := by simpa only [inv_inv] using inv_row hk w.inverse i

theorem not_linear (b : Family) : kind b ≠ .linear := by cases b <;> decide

theorem dim_bounds (b : Family) (n : ℕ) :
    2 * n ≤ (kind b).dim n ∧ (kind b).dim n ≤ 2 * n + 1 := by
  cases b <;> simp [kind, Kind.dim]

variable {b : Family}

abbrev I (b : Family) (n : ℕ) := Coord (kind b) n

theorem mid_fixed (i : I b n) (hi : ¬ i.val < n) (hi' : ¬ i.rev.val < n) : i.rev = i := by
  have := dim_bounds b n
  apply Fin.ext
  rw [Fin.val_rev] at hi' ⊢
  omega

theorem left_lt (i : Fin n) : left (kind b) i < (left (kind b) i).rev := by
  have := rev_left_not_lt (kind b) (not_linear b) i
  rw [Fin.lt_def]
  exact lt_of_lt_of_le (show (left (kind b) i).val < n from i.isLt) (not_lt.mp this)

theorem signed_of_rev (P : Equiv.Perm (I b n)) (h : ∀ i, P i.rev = (P i).rev) :
    ∃ a : Signed n, ∀ i, row (kind b) a i = P i := by
  let L := left (kind b) (n := n)
  have ne (i : Fin n) : (P (L i)).rev ≠ P (L i) := by
    rw [← h]; exact P.injective.ne (left_lt i).ne'
  have rep (i : Fin n) : ∃ j : Fin n, P (L i) = L j ∨ P (L i) = (L j).rev := by
    rcases coord_cases _ (P (L i)) with ⟨j, hj⟩ | ⟨_, j, hj⟩ | ⟨hi, hi'⟩
    · exact ⟨j, .inl hj⟩
    · exact ⟨j, .inr hj⟩
    · exact (ne i (mid_fixed _ hi hi')).elim
  choose f hf using rep
  have inj : Function.Injective f := by
    intro i j he
    have r := hf i
    rw [he] at r
    have hn : L i ≠ (L j).rev := by
      have h1 : (L i).val < n := i.isLt
      have h2 : ¬ (L j).rev.val < n := rev_left_not_lt _ (not_linear b) j
      exact fun e => h2 (e ▸ h1)
    have l : L i = L j := by
      apply P.injective
      rcases r with r | r <;> rcases hf j with s | s
      · rw [r, s]
      · exact (hn (P.injective (by rw [h, r, s, Fin.rev_rev]))).elim
      · exact (hn (P.injective (by rw [h, r, s]))).elim
      · rw [r, s]
    exact Fin.ext (congrArg (fun x : I b n => x.val) l)
  let w : Signed n := ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => decide (P (L i) ≠ L (f i))⟩
  have first (i : Fin n) : row (kind b) w (L i) = P (L i) := by
    rw [show L = left (kind b) from rfl, row_left]
    change (if decide (P (L i) ≠ L (f i)) then (L (f i)).rev else L (f i)) = _
    by_cases e : P (L i) = L (f i)
    · simp only [e, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact e.symm
    · simp only [e, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact ((hf i).resolve_left e).symm
  refine ⟨w, fun i => ?_⟩
  rcases coord_cases _ i with ⟨x, rfl⟩ | ⟨hk, x, rfl⟩ | ⟨hi, hi'⟩
  · exact first x
  · have hx : row (kind b) w (left (kind b) x) = P (left (kind b) x) := first x
    rw [h, ← hx, row_left, row_rev_left _ hk]
    split <;> simp
  · have he := mid_fixed i hi hi'
    have he' := h i
    rw [he] at he'
    rw [row_middle _ _ _ hi hi']
    rw [Fin.ext_iff, Fin.val_rev] at he he'
    apply Fin.ext
    omega

theorem signed_injective (b : Family) {a w : Signed n}
    (h : ∀ i, row (kind b) a i = row (kind b) w i) : a = w := by
  have he (i : Fin n) : a.perm i = w.perm i ∧ a.flip i = w.flip i := by
    have hi := h (left (kind b) i)
    rw [row_left, row_left] at hi
    have h1 := rev_left_not_lt _ (not_linear b) (a.perm i)
    have h2 := rev_left_not_lt _ (not_linear b) (w.perm i)
    cases ha : a.flip i <;> cases hw : w.flip i <;>
      simp only [ha, hw, Bool.false_eq_true, ↓reduceIte, Fin.rev_inj] at hi <;>
      rw [Fin.ext_iff] at hi <;> simp only [left] at hi h1 h2 <;> simp [Fin.ext_iff] <;> omega
  exact Signed.ext (Equiv.ext fun i => (he i).1) (funext fun i => (he i).2)

/-! ### Detecting the positive Levi coroots in the defining representation -/

def lab (b : Family) (c : Cuts n) (i : I b n) : ℤ := -exponent (kind b) (level b c).level i

theorem exp_rev (x : Lattice n) (i : I b n) :
    exponent (kind b) x i.rev = -exponent (kind b) x i := by
  rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨hk, j, rfl⟩ | ⟨hi, hi'⟩
  · rw [exponent_rev_left _ (not_linear b), exponent_left]
  · rw [Fin.rev_rev, exponent_rev_left _ hk, exponent_left, neg_neg]
  · rw [mid_fixed i hi hi', exponent_middle _ _ _ hi hi', neg_zero]

theorem selfDual (b : Family) (c : Cuts n) : SelfDualBlocks.IsSelfDual (lab b c) := by
  intro i
  simp only [lab, exp_rev]

def height (n : ℕ) : Lattice n := fun i => (n : ℤ) - i.val

theorem exp_strict (b : Family) (n : ℕ) : StrictAnti (exponent (kind b) (height n)) := by
  intro i j hij
  have := dim_bounds b n
  rw [Fin.lt_def] at hij
  unfold exponent
  split_ifs <;> simp only [height, Fin.val_rev] at * <;> omega

theorem exp_row (a : Signed n) (x : Lattice n) (i : I b n) :
    exponent (kind b) x (row (kind b) a i) = exponent (kind b) (a.inverse.act x) i := by
  have aux (j : Fin n) : exponent (kind b) x (row (kind b) a (left (kind b) j)) =
      a.inverse.act x j := by
    rw [row_left]
    cases hj : a.flip j <;> simp [exponent_left, exponent_rev_left _ (not_linear b),
      Signed.inverse, Signed.act, hj]
  rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨hk, j, rfl⟩ | ⟨hi, hi'⟩
  · rw [aux, exponent_left]
  · rw [show row (kind b) a (left (kind b) j).rev =
        (row (kind b) a (left (kind b) j)).rev by
          rw [row_rev_left _ hk, row_left]; split <;> simp,
        exp_rev, aux, exponent_rev_left _ hk]
  · rw [row_middle _ _ _ hi hi', exponent_middle _ _ _ hi hi', exponent_middle _ _ _ hi hi']

theorem dot_act (a : Signed n) (r x : Lattice n) :
    dotProduct (a.act r) x = dotProduct r (a.inverse.act x) := by
  unfold dotProduct
  rw [← Equiv.sum_comp a.perm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : a.flip i <;> simp [Signed.act, Signed.inverse, hi]

/-- The difference of two weights and a coroot have the same sign on every
cocharacter. This formulation also covers the factor of two in types B and C. -/
def Tests (i j : I b n) (r : Lattice n) : Prop :=
  ∀ x : Lattice n, 0 < dotProduct r x ↔ exponent (kind b) x j < exponent (kind b) x i

theorem Tests.rev {i j : I b n} {r : Lattice n} (h : Tests i j r) : Tests j.rev i.rev r := by
  intro x
  rw [h, exp_rev, exp_rev, neg_lt_neg_iff]

theorem Tests.act {i j : I b n} {r : Lattice n} (h : Tests i j r) (a : Signed n) :
    Tests (row (kind b) a i) (row (kind b) a j) (a.act r) := by
  intro x
  rw [dot_act, h, exp_row, exp_row]

theorem Tests.mem {i j : I b n} {r : Lattice n} (h : Tests i j r)
    (hr : r ∈ positive (kind b) n ∨ -r ∈ positive (kind b) n) (c : Cuts n) :
    r ∈ (level b c).pos ↔ lab b c i = lab b c j ∧ i < j := by
  have hp : r ∈ positive (kind b) n ↔ i < j := by
    rw [← (exp_strict b n).lt_iff_gt, ← h]
    refine ⟨Coroot.height_pos, fun hpos => hr.resolve_right fun hn => ?_⟩
    have hn' := Coroot.height_pos hn
    rw [neg_dotProduct] at hn'
    unfold height at hpos
    omega
  have e : dotProduct r (level b c).level = 0 ↔ lab b c i = lab b c j := by
    have h₁ := h (level b c).level
    have h₂ := h (-(level b c).level)
    have neg (x : Lattice n) (u : I b n) : exponent (kind b) (-x) u = -exponent (kind b) x u := by
      unfold exponent; split_ifs <;> simp
    rw [dotProduct_neg, neg, neg] at h₂
    unfold lab
    omega
  rw [Levi.pos, Finset.mem_filter, hp, e, and_comm]

theorem test_diff (i j : Fin n) : Tests (left (kind b) i) (left (kind b) j) (axis i - axis j) := by
  intro x
  simp [axis, sub_dotProduct, exponent_left]

theorem test_sum (i j : Fin n) : Tests (left (kind b) i) (left (kind b) j).rev (axis i + axis j) := by
  intro x
  simp only [axis, add_dotProduct, single_dotProduct, one_mul, exponent_left, exp_rev]
  omega

theorem coroot_pair {r : Lattice n} (hr : r ∈ positive (kind b) n) :
    ∃ i j : I b n, Tests i j r := by
  rcases Coroot.positive_iff.mp hr with ⟨i, j, _, rfl⟩ | ⟨_, i, j, _, rfl⟩ |
    ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩
  · exact ⟨_, _, test_diff i j⟩
  · exact ⟨_, _, test_sum i j⟩
  · exact ⟨_, _, test_sum i i⟩
  · refine ⟨left (kind b) i, (left (kind b) i).rev, fun x => ?_⟩
    simp only [axis, single_dotProduct, one_mul, exp_rev, exponent_left]
    omega

theorem pair_coroot {i j : I b n} (hij : i < j) :
    ∃ r ∈ positive (kind b) n, Tests i j r := by
  have first (u : Fin n) (v : I b n) (h : left (kind b) u < v) :
      ∃ r ∈ positive (kind b) n, Tests (left (kind b) u) v r := by
    have single (he : ∀ x : Lattice n,
        exponent (kind b) x v < x u ↔ 0 < x u) :
        ∃ r ∈ positive (kind b) n, Tests (left (kind b) u) v r := by
      cases b
      · refine ⟨axis u, Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨rfl, u, rfl⟩))), fun x => ?_⟩
        rw [exponent_left, he]; simp [axis]
      · refine ⟨axis u + axis u, Coroot.positive_iff.mpr (.inr (.inr (.inl ⟨rfl, u, rfl⟩))), fun x => ?_⟩
        rw [exponent_left, he]
        simp only [add_dotProduct, axis, single_dotProduct, one_mul]; omega
    rcases coord_cases _ v with ⟨w, rfl⟩ | ⟨_, w, rfl⟩ | ⟨hv, hv'⟩
    · exact ⟨_, Coroot.positive_iff.mpr (.inl ⟨u, w, h, rfl⟩), test_diff u w⟩
    · rcases lt_trichotomy u w with hlt | rfl | hgt
      · exact ⟨_, Coroot.positive_iff.mpr (.inr (.inl ⟨not_linear b, u, w, hlt, rfl⟩)), test_sum u w⟩
      · apply single; intro x; rw [exp_rev, exponent_left]; omega
      · exact ⟨_, Coroot.positive_iff.mpr (.inr (.inl ⟨not_linear b, w, u, hgt, add_comm _ _⟩)),
          test_sum u w⟩
    · exact single fun x => by rw [exponent_middle _ _ _ hv hv']
  by_cases hi : i.val < n
  · exact first ⟨i.val, hi⟩ j hij
  have hj : j.rev.val < n := by
    have := dim_bounds b n
    rw [Fin.lt_def] at hij
    rw [Fin.val_rev]; omega
  obtain ⟨r, hr, ht⟩ := first ⟨j.rev.val, hj⟩ i.rev (Fin.rev_lt_rev.mpr hij)
  have hh : Tests j.rev i.rev r := ht
  exact ⟨r, hr, by simpa only [Fin.rev_rev] using hh.rev⟩

variable {c d : Cuts n}

theorem relative_order (hr : (level b c).Relative (level b d) a) :
    Ordered (lab b c) (row (kind b) a) := by
  intro i j he hij
  obtain ⟨r, hp, ht⟩ := pair_coroot hij
  have hm := (ht.mem (.inl hp) c).mpr ⟨he, hij⟩
  exact (((ht.act a).mem (Coroot.act_sign hr.1 hp) d).mp (hr.act_mem_pos_iff.mpr hm)).2

theorem maps_pos (ho : Ordered (lab b c) (row (kind b) a))
    (he : ∀ i j, lab b c i = lab b c j → lab b d (row (kind b) a i) = lab b d (row (kind b) a j))
    {r : Lattice n} (hr : r ∈ (level b c).pos) : a.act r ∈ (level b d).pos := by
  have hp := (Finset.mem_filter.mp hr).1
  obtain ⟨i, j, ht⟩ := coroot_pair hp
  obtain ⟨hij, hij'⟩ := (ht.mem (.inl hp) c).mp hr
  exact ((ht.act a).mem (Coroot.act_sign (valid (not_linear b) a) hp) d).mpr
    ⟨he i j hij, ho i j hij hij'⟩

theorem relative_of_order (ho : Ordered (lab b c) (row (kind b) a))
    (he : ∀ i j, lab b c i = lab b c j ↔ lab b d (row (kind b) a i) = lab b d (row (kind b) a j)) :
    (level b c).Relative (level b d) a := by
  have inv (i : I b n) : row (kind b) a (row (kind b) a.inverse i) = i :=
    (perm (not_linear b) a).apply_symm_apply i
  have he' (i j : I b n) (e : lab b d i = lab b d j) :
      lab b c (row (kind b) a.inverse i) = lab b c (row (kind b) a.inverse j) :=
    (he _ _).mpr (by rw [inv, inv, e])
  have ho' : Ordered (lab b d) (row (kind b) a.inverse) := by
    intro i j h hij
    by_contra! hle
    rcases hle.eq_or_lt with h' | h'
    · exact hij.ne' (by rw [← inv j, h', inv])
    · have := ho _ _ (he' j i h.symm) h'
      rw [inv, inv] at this
      exact hij.not_ge this.le
  refine ⟨valid (not_linear b) _, fun x => ?_, Finset.ext fun r => ?_⟩
  · change a.act ((Signed.identity n).act x) = (Signed.identity n).act _
    rw [id_act, id_act]
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact maps_pos ho (fun i j => (he i j).mp) hs
    · intro hr
      exact ⟨_, maps_pos ho' he' hr, by simpa only [inv_inv] using inv_act a.inverse r⟩

/-! ### Coordinates, torus elements and adjacent entries -/

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] SplitBC.padic_charZero

abbrev G (F : PadicField.{u} p) (b : Family) (n : ℕ) := ↥(points b n F.Carrier)
abbrev A (F : PadicField.{u} p) (b : Family) (n : ℕ) := frame F b n
abbrev D (F : PadicField.{u} p) (b : Family) (c : Cuts n) := SplitBC.standardParabolic (b := b) F c
abbrev M (F : PadicField.{u} p) (b : Family) (c : Cuts n) :=
  (D F b c).M ⊓ (A F b n).connected

variable {g m : G F b n}

theorem read_mul (g m : G F b n) : (A F b n).read (g * m) = (A F b n).read g * (A F b n).read m := by
  cases b <;> rfl

theorem read_inj : Function.Injective (A F b n).read := by
  intro g m h; cases b <;> exact Subtype.ext (Units.ext h)

theorem dim_size (b : Family) (n : ℕ) : (kind b).dim n = SplitBC.size b n := by cases b <;> rfl

def idx (i : I b n) : Index b n := ⟨i.val, (dim_size b n) ▸ i.isLt⟩

theorem lab_eq (c : Cuts n) (i : I b n) : lab b c i = cutLabel b c (idx i) := by
  have aux (j : Fin n) : lab b c (left (kind b) j) = cutLabel b c (SplitBC.row b j) := by
    rw [lab, exponent_left]; exact neg_neg _
  have rev (j : I b n) : idx j.rev = (idx j).rev := by cases b <;> rfl
  rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨_, j, rfl⟩ | ⟨hi, hi'⟩
  · exact aux j
  · rw [selfDual b c _, aux, rev, cutLabel_isSelfDual c _]; rfl
  · have h₁ := selfDual b c i
    have h₂ := cutLabel_isSelfDual (b := b) c (idx i)
    rw [← rev, mid_fixed i hi hi'] at h₂
    rw [mid_fixed i hi hi'] at h₁
    omega

theorem mono (b : Family) (c : Cuts n) : Monotone (lab b c) := by
  intro i j hij
  rw [lab_eq, lab_eq]; exact cutLabel_monotone c (show idx i ≤ idx j from hij)

theorem mem (g : G F b n) : g ∈ M F b c ↔ SelfDualBlocks.IsBlockDiagonal (lab b c) ((A F b n).read g) := by
  have h : (A F b n).connected = ⊤ := rfl
  rw [M, h, inf_top_eq, show lab b c = fun i => cutLabel b c (idx i) from funext (lab_eq c)]
  cases b <;> exact SelfDualBlocks.mem_leviSubgroup_iff F.Carrier (cutLabel_monotone c) g.val

theorem diag_mem (c : Cuts n) (hd : (A F b n).Diagonal g) : g ∈ M F b c :=
  (mem g).mpr fun i j h => hd i j (fun e => h (congrArg _ e))

section Raw

open SplitBC (nextCol rootMatrix rootVector)
variable {K : Type u} [Field K] [CharZero K]

/-- A torus element for any assignment of opposite integral weights. -/
theorem torus_raw (K : Type u) [Field K] [CharZero K] (l : Index b n → ℤ)
    (hl : SelfDualBlocks.IsSelfDual l) :
    ∃ g : points b n K, g.val.val = Matrix.diagonal (fun i => (2 : K) ^ l i) := by
  let t : Fin n → Kˣ := fun i => Units.mk0 (2 : K) two_ne_zero ^ l (SplitBC.row b i)
  refine ⟨⟨_, (SplitBC.torusStatement K b n).2.1 t⟩, ?_⟩
  change Matrix.diagonal (fun i => (SplitBC.weight b i t).val) = _
  congr 1
  funext i
  unfold SplitBC.weight
  split_ifs with hi hi'
  · change ((Units.mk0 (2 : K) two_ne_zero ^ l i).val : K) = _
    rw [Units.val_zpow_eq_zpow_val]; rfl
  · change (((Units.mk0 (2 : K) two_ne_zero ^ l i.rev)⁻¹).val : K) = _
    rw [hl i, zpow_neg, _root_.inv_inv, Units.val_zpow_eq_zpow_val]; rfl
  · have hf : i.rev = i := by
      rw [Fin.ext_iff, Fin.val_rev]
      rw [Fin.val_rev] at hi'
      cases b <;> simp only [SplitBC.size] at * <;> omega
    have h := hl i
    rw [hf] at h
    rw [show l i = 0 by omega, zpow_zero]
    rfl

omit [CharZero K] in
theorem pair_raw (g : points b n K) (f : Index b n → K) (hg : g.val.val = Matrix.diagonal f)
    (i : Index b n) : f i * f i.rev = 1 := by
  have e : g.val.valᵀ * SplitBC.gram b n K * g.val.val = SplitBC.gram b n K := g.property.1
  rw [hg, Matrix.diagonal_transpose] at e
  have h := congrArg (fun X : SplitBC.Mat b n K => X i i.rev) e
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, SplitBC.gram, Matrix.of_apply, ite_true] at h
  split at h <;> simpa using h

/-- An adjacent pair with equal labels belongs to a root subgroup in the Levi.
Both entries related by the form occur in the same root matrix. -/
theorem root_step (K : Type u) [Field K] [CharZero K] (l : Index b n → ℤ)
    (hl : SelfDualBlocks.IsSelfDual l) (i : Fin n) (he : l (SplitBC.row b i) = l (nextCol b i)) :
    ∃ g : points b n K, SelfDualBlocks.IsBlockDiagonal l g.val.val ∧
      (∀ x y, y < x → g.val.val x y = 0) ∧ g.val.val (SplitBC.row b i) (nextCol b i) ≠ 0 ∧
      g.val.val (nextCol b i).rev (SplitBC.row b i).rev ≠ 0 := by
  let g := (SplitBC.rootHom b i (SplitBC.rootLaws (F := K) b i) (Multiplicative.ofAdd (1 : K))).val
  have hg : g.val.val = rootMatrix b i (1 : K) := rfl
  refine ⟨g, ?_⟩
  rw [hg, SplitBC.rootMatrix_own_entry]
  refine ⟨?_, (SplitBC.rootMatrix_unitriangular b i (1 : K)).1, one_ne_zero, ?_⟩
  · intro x y h
    have hxy : x ≠ y := fun e => h (congrArg _ e)
    have h₁ : ¬(SplitBC.row b i = x ∧ nextCol b i = y) := by rintro ⟨rfl, rfl⟩; exact h he
    have h₂ : ¬((nextCol b i).rev = x ∧ (SplitBC.row b i).rev = y) := by
      rintro ⟨rfl, rfl⟩; apply h; rw [hl _, hl _, he]
    have h₃ (ho : b = .oddSO ∧ i.val + 1 = n) : ¬(SplitBC.row b i = x ∧ (SplitBC.row b i).rev = y) := by
      rintro ⟨rfl, rfl⟩
      have hf : (nextCol b i).rev = nextCol b i := by
        rw [Fin.ext_iff, Fin.val_rev]; simp [nextCol, ho.1, SplitBC.size]; omega
      have e := hl (nextCol b i)
      rw [hf] at e
      apply h; rw [hl _, he, ← e]
    unfold rootMatrix rootVector
    split_ifs <;> simp [Matrix.one_apply_ne hxy, Matrix.single_apply, *]
    grind
  · have hne : (nextCol b i).rev ≠ (SplitBC.row b i).rev :=
      (Fin.rev_lt_rev.mpr (show SplitBC.row b i < nextCol b i from Nat.lt_succ_self _)).ne
    by_cases hs : b = .sp ∧ i.val + 1 = n
    · have e : (SplitBC.row b i).rev = nextCol b i := by
        rw [Fin.ext_iff, Fin.val_rev]; simp [SplitBC.row, nextCol, hs.1, SplitBC.size]; omega
      rw [← e, Fin.rev_rev, e, SplitBC.rootMatrix_own_entry]; exact one_ne_zero
    · have e : SplitBC.row b i ≠ (nextCol b i).rev := by
        rw [Ne, Fin.ext_iff, Fin.val_rev]
        cases b <;> simp [SplitBC.row, nextCol, SplitBC.size] at * <;> omega
      unfold rootMatrix
      split <;> simp [rootVector, hs, hne, e]

theorem step_raw (K : Type u) [Field K] [CharZero K] (l : Index b n → ℤ)
    (hl : SelfDualBlocks.IsSelfDual l) (x y : Index b n) (h : x.val + 1 = y.val) (e : l x = l y) :
    ∃ g : points b n K, SelfDualBlocks.IsBlockDiagonal l g.val.val ∧
      (∀ x y, y < x → g.val.val x y = 0) ∧ g.val.val x y ≠ 0 := by
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hy : nextCol b i = y := Fin.ext h
    obtain ⟨g, hm, hu, he, _⟩ := root_step K l hl i (by rw [hy]; exact e)
    exact ⟨g, hm, hu, by rw [← hy]; exact he⟩
  · have hr : y.rev.val < n := by
      rw [Fin.val_rev]; cases b <;> simp only [SplitBC.size] at * <;> omega
    let i : Fin n := ⟨y.rev.val, hr⟩
    have hy : nextCol b i = x.rev := by
      rw [Fin.ext_iff]; change y.rev.val + 1 = x.rev.val
      rw [Fin.val_rev, Fin.val_rev]; omega
    have hx' : SplitBC.row b i = y.rev := rfl
    obtain ⟨g, hm, hu, _, he⟩ := root_step K l hl i (by rw [hy, hx', hl _, hl _, e])
    rw [hy, hx', Fin.rev_rev, Fin.rev_rev] at he
    exact ⟨g, hm, hu, he⟩

end Raw

theorem step (F : PadicField.{u} p) (i j : I b n) (h : i.val + 1 = j.val)
    (he : lab b c i = lab b c j) :
    ∃ g ∈ M F b c, (A F b n).Upper g ∧ (A F b n).read g i j ≠ 0 := by
  simp only [mem]
  cases b
  · exact step_raw (b := .sp) (n := n) F.Carrier (lab .sp c) (selfDual .sp c) i j h he
  · exact step_raw (b := .oddSO) (n := n) F.Carrier (lab .oddSO c) (selfDual .oddSO c) i j h he

theorem torus (F : PadicField.{u} p) (l : I b n → ℤ) (hl : SelfDualBlocks.IsSelfDual l) :
    ∃ g : G F b n, (A F b n).read g = Matrix.diagonal (fun i => (2 : F.Carrier) ^ l i) := by
  cases b
  · exact torus_raw (b := .sp) (n := n) F.Carrier l hl
  · exact torus_raw (b := .oddSO) (n := n) F.Carrier l hl

theorem pair {f : I b n → F.Carrier} (hg : (A F b n).read g = Matrix.diagonal f)
    (i : I b n) : f i * f i.rev = 1 := by
  cases b <;> exact pair_raw g f hg i

/-- A transitive relation tested on successive positions holds throughout a block. -/
theorem chain (R : I b n → I b n → Prop) (tr : ∀ i j k, R i j → R j k → R i k)
    (hs : ∀ i j, i.val + 1 = j.val → lab b c i = lab b c j → R i j)
    (i j : I b n) (he : lab b c i = lab b c j) (hlt : i < j) : R i j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [Fin.lt_def] at hlt
    by_cases h : i.val + 1 = j.val
    · exact hs i j h he
    let k : I b n := ⟨j.val - 1, by omega⟩
    have hik : i < k := by rw [Fin.lt_def]; dsimp [k]; omega
    have hkj : k < j := by rw [Fin.lt_def]; dsimp [k]; omega
    have e : lab b c i = lab b c k := le_antisymm (mono _ _ hik.le)
      ((mono b c hkj.le).trans he.ge)
    exact tr i k j (ih k hkj e hik) (hs k j (by dsimp [k]; omega) (e.symm.trans he))

theorem pow_inj (F : PadicField.{u} p) : Function.Injective (fun z : ℤ => (2 : F.Carrier) ^ z) := by
  intro i j he
  apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  apply Rat.cast_injective (α := F.Carrier)
  simpa using he

theorem transversal (g : G F b n) :
    ∃ P : Equiv.Perm (I b n), ∀ i, (A F b n).read g (P i) i ≠ 0 := by
  classical
  have hdet : ((A F b n).read g).det ≠ 0 := by
    cases b <;> exact (Matrix.isUnit_iff_isUnit_det _ |>.mp g.val.isUnit).ne_zero
  rw [Matrix.det_apply'] at hdet
  obtain ⟨P, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨P, fun i hi => hp ?_⟩
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem conjugate (g m : G F b n) :
    (A F b n).read g * (A F b n).read m = (A F b n).read (g * m * g⁻¹) * (A F b n).read g := by
  rw [← read_mul, ← read_mul, inv_mul_cancel_right]

theorem diag_of_eq {f : I b n → F.Carrier} (h : (A F b n).read g = Matrix.diagonal f) :
    (A F b n).Diagonal g := by
  intro i j he
  rw [h, Matrix.diagonal_apply_ne _ he]

theorem diag_eq (hd : (A F b n).Diagonal g) :
    ∃ f, (A F b n).read g = Matrix.diagonal f := by
  refine ⟨fun i => (A F b n).read g i i, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]
  · rw [hd i j h, Matrix.diagonal_apply_ne _ h]

theorem intertwine {X : Square (kind b) n F.Carrier} {s t : I b n → F.Carrier}
    (h : X * Matrix.diagonal s = Matrix.diagonal t * X) {i j : I b n} (he : X i j ≠ 0) :
    s j = t i := by
  have hh := congrArg (fun Y : Square (kind b) n F.Carrier => Y i j) h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at hh
  exact mul_right_cancel₀ he hh

/-! ### Matching blocks by their central characters -/

theorem regular (F : PadicField.{u} p) (b : Family) (n : ℕ) :
    ∃ z : G F b n, ∃ f : I b n → F.Carrier, Function.Injective f ∧
      (A F b n).read z = Matrix.diagonal f := by
  obtain ⟨z, hz⟩ := torus F (exponent (kind b) (height n)) (exp_rev (height n))
  exact ⟨z, _, (pow_inj F).comp (exp_strict b n).injective, hz⟩

theorem central_diag (h : ∀ m ∈ M F b c, m * g = g * m) :
    ∃ f : I b n → F.Carrier, (A F b n).read g = Matrix.diagonal f ∧
      ∀ i j, lab b c i = lab b c j → f i = f j := by
  obtain ⟨z, t, ht, hz⟩ := regular F b n
  have e (m) (hm : m ∈ M F b c) := congrArg (A F b n).read (h m hm)
  have hd : (A F b n).Diagonal g := by
    have eq := e z (diag_mem c (diag_of_eq hz))
    rw [read_mul, read_mul, hz] at eq
    intro i j hij
    by_contra hne
    exact hij (ht (intertwine eq.symm hne).symm)
  obtain ⟨f, hf⟩ := diag_eq hd
  have aux (i j : I b n) (hij : i.val + 1 = j.val) (he : lab b c i = lab b c j) : f i = f j := by
    obtain ⟨m, hm, _, hn⟩ := step F i j hij he
    have eq := e m hm
    rw [read_mul, read_mul, hf] at eq
    exact (intertwine eq hn).symm
  have hh := chain (fun i j => f i = f j) (fun _ _ _ => Eq.trans) aux
  refine ⟨f, hf, fun i j he => ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hh i j he hlt
  · rfl
  · exact (hh j i he.symm hgt).symm

abbrev Carries (c d : Cuts n) (g : G F b n) := (A F b n).CarriesConnected (D F b c) (D F b d) g
abbrev Based (c d : Cuts n) (g : G F b n) := (A F b n).Based (D F b c) (D F b d) g

theorem carries_inv (hg : Carries c d g) : Carries d c g⁻¹ := by
  intro m
  simpa only [_root_.inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
    (hg (g⁻¹ * m * g)).symm

theorem central_test (hg : Carries c d g) :
    ∃ f : I b n → F.Carrier,
      (∀ i, f i * f i.rev = 1) ∧ (∀ i j, lab b d i = lab b d j → f i = f j) ∧
      (A F b n).read g * Matrix.diagonal (fun i => (2 : F.Carrier) ^ lab b c i) =
        Matrix.diagonal f * (A F b n).read g := by
  obtain ⟨z, hz⟩ := torus F _ (selfDual b c)
  have hc (m) (hm : m ∈ M F b c) : m * z = z * m := by
    apply read_inj
    rw [read_mul, read_mul, hz]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : lab b c i = lab b c j
    · rw [h, mul_comm]
    · rw [(mem m).mp hm _ _ h, mul_zero, zero_mul]
  have hh : ∀ m ∈ M F b d, m * (g * z * g⁻¹) = (g * z * g⁻¹) * m := by
    intro m hm
    have eq := hc _ ((carries_inv hg m).mp hm)
    rw [_root_.inv_inv] at eq
    have he := congrArg (fun x => g * x * g⁻¹) eq
    group at he ⊢
    exact he
  obtain ⟨f, hf, he⟩ := central_diag hh
  refine ⟨f, pair hf, he, ?_⟩
  rw [← hz, ← hf, conjugate]

/-- Equality of the two block labels is equivalent for any two nonzero
entries, and the target labels on a transversal respect reversal. -/
theorem support (hg : Carries c d g) :
    (∀ i j x y, (A F b n).read g i x ≠ 0 → (A F b n).read g j y ≠ 0 →
      (lab b c x = lab b c y ↔ lab b d i = lab b d j)) ∧
    ∀ i j x, (A F b n).read g i x ≠ 0 → (A F b n).read g j x.rev ≠ 0 →
      lab b d j = -lab b d i := by
  obtain ⟨f, _, hf, e⟩ := central_test hg
  obtain ⟨t, ht, ht', e'⟩ := central_test (carries_inv hg)
  have e'' : (A F b n).read g * Matrix.diagonal t =
      Matrix.diagonal (fun i => (2 : F.Carrier) ^ lab b d i) * (A F b n).read g := by
    have he := congrArg (fun X => (A F b n).read g * X * (A F b n).read g) e'.symm
    have one : (A F b n).read 1 = 1 := by cases b <;> rfl
    rwa [← mul_assoc _ ((A F b n).read g⁻¹), ← read_mul, mul_inv_cancel, one, one_mul,
      mul_assoc _ _ ((A F b n).read g), mul_assoc _ ((A F b n).read g⁻¹), ← read_mul,
      inv_mul_cancel, one, mul_one] at he
  constructor
  · intro i j x y hx hy
    constructor
    · intro he
      apply pow_inj F
      exact (intertwine e'' hx).symm.trans ((ht' _ _ he).trans (intertwine e'' hy))
    · intro he
      apply pow_inj F
      exact (intertwine e hx).trans ((hf _ _ he).trans (intertwine e hy).symm)
  · intro i j x hx hy
    apply pow_inj F
    change (2 : F.Carrier) ^ lab b d j = (2 : F.Carrier) ^ (-lab b d i)
    rw [zpow_neg, ← intertwine e'' hx, ← intertwine e'' hy]
    exact (inv_eq_of_mul_eq_one_right (ht x)).symm

/-! ### Monomial transporters -/

/-- One nonzero entry in each column, along `P`. -/
def Along (P : Equiv.Perm (I b n)) (g : G F b n) : Prop :=
  ∀ i j, (A F b n).read g i j ≠ 0 ↔ P j = i

variable {P : Equiv.Perm (I b n)}

theorem along_of_based (hg : Based c d g) (h : ∀ i, (A F b n).read g (P i) i ≠ 0) :
    Along P g := by
  obtain ⟨z, f, hf, hz⟩ := regular F b n
  have hd := diag_of_eq hz
  obtain ⟨t, ht⟩ := diag_eq ((hg.2 z (diag_mem c hd)).2.mp hd)
  have e := conjugate g z
  rw [hz, ht] at e
  intro i j
  obtain ⟨i, rfl⟩ := P.surjective i
  constructor
  · intro hne
    exact congrArg P (hf ((intertwine e hne).trans (intertwine e (h i)).symm))
  · rintro he; rw [← he]; exact h _

theorem along_matrix (he : (A F b n).read g = matrix (kind b) F.Carrier a) :
    Along (perm (not_linear b) a) g := by
  obtain ⟨Q, hQ⟩ := transversal g
  have hh (i j) (hne : (A F b n).read g i j ≠ 0) : row (kind b) a j = i := by
    rw [he, matrix] at hne
    by_contra h; exact hne (ite_eq_right h)
  intro i j
  refine ⟨hh _ _, fun e => ?_⟩
  change row (kind b) a j = i at e
  rw [← e, hh _ _ (hQ j)]
  exact hQ _

theorem Along.mul_left (h : Along P g) (m : G F b n) (i j : I b n) :
    (A F b n).read (g * m) (P i) j = (A F b n).read g (P i) i * (A F b n).read m i j := by
  rw [read_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro x _ hx
    rw [not_ne_iff.mp (mt (h _ _).mp (P.injective.ne hx)), zero_mul]
  · simp

theorem Along.conj (h : Along P g) (m : G F b n) (i j : I b n) :
    (A F b n).read (g * m * g⁻¹) (P i) (P j) = 0 ↔ (A F b n).read m i j = 0 := by
  have e := h.mul_left m i j
  rw [read_mul, conjugate, Matrix.mul_apply, Finset.sum_eq_single (P j)] at e
  · have hh := congrArg (· = (0 : F.Carrier)) e
    simpa only [mul_eq_zero, (h _ _).mpr rfl, or_false, false_or, eq_iff_iff] using hh
  · intro x _ hx
    rw [not_ne_iff.mp (mt (h _ _).mp hx.symm), mul_zero]
  · simp

theorem ordered_of_based (hg : Based c d g) (h : Along P g) : Ordered (lab b c) P := by
  apply chain (fun i j => P i < P j) (fun _ _ _ => lt_trans)
  intro i j hij he
  obtain ⟨m, hm, hu, hn⟩ := step F i j hij he
  have hne : P i ≠ P j := P.injective.ne (by rw [Ne, Fin.ext_iff]; omega)
  exact lt_of_not_ge fun hle => hn ((h.conj m i j).mp
    ((hg.2 m hm).1.mp hu _ _ (lt_of_le_of_ne hle hne.symm)))

theorem based_of_ordered (hg : Carries c d g) (h : Along P g) (ho : Ordered (lab b c) P) :
    Based c d g := by
  refine ⟨hg, fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro hu i j hij
    obtain ⟨i, rfl⟩ := P.surjective i
    obtain ⟨j, rfl⟩ := P.surjective j
    apply (h.conj m i j).mpr
    by_cases he : lab b c i = lab b c j
    · apply hu
      by_contra! hle
      rcases hle.eq_or_lt with e | e
      · exact hij.ne (congrArg P e.symm)
      · exact hij.not_ge (ho i j he e).le
    · exact (mem m).mp hm i j he
  · intro hu i j hij
    by_cases he : lab b c i = lab b c j
    · exact (h.conj m i j).mp (hu _ _ (ho j i he.symm hij))
    · exact (mem m).mp hm i j he
  · intro hd i j hij
    obtain ⟨i, rfl⟩ := P.surjective i
    obtain ⟨j, rfl⟩ := P.surjective j
    exact (h.conj m i j).mpr (hd i j (fun e => hij (congrArg P e)))
  · exact fun hd i j hij => (h.conj m i j).mp (hd _ _ (P.injective.ne hij))

/-! ### The two quotient descriptions -/

def Factors (c d : Cuts n) (g : G F b n) (a : Signed n) : Prop :=
  (A F b n).Allows a ∧ (level b c).Relative (level b d) a ∧
    ∃ m ∈ M F b c, (A F b n).read g = matrix (kind b) F.Carrier a * (A F b n).read m

def DiagFactors (c d : Cuts n) (g : G F b n) (a : Signed n) : Prop :=
  (A F b n).Allows a ∧ (level b c).Relative (level b d) a ∧
    ∃ m ∈ M F b c, (A F b n).Diagonal m ∧
      (A F b n).read g = matrix (kind b) F.Carrier a * (A F b n).read m

theorem DiagFactors.factors (h : DiagFactors c d g a) : Factors c d g a := by
  obtain ⟨ha, hr, m, hm, _, he⟩ := h
  exact ⟨ha, hr, m, hm, he⟩

theorem carries_mul {z : G F b n} (hz : Carries c d z) (hm : m ∈ M F b c) :
    Carries c d (z * m) := by
  intro x
  rw [mul_inv_rev, mul_assoc z m x, ← mul_assoc, mul_assoc z (m * x), ← hz]
  change x ∈ M F b c ↔ m * x * m⁻¹ ∈ M F b c
  constructor
  · exact fun h => (M F b c).mul_mem ((M F b c).mul_mem hm h) ((M F b c).inv_mem hm)
  · intro h
    have hh := (M F b c).mul_mem ((M F b c).mul_mem ((M F b c).inv_mem hm) h) hm
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using hh

theorem Along.mul_diag {z : G F b n} (h : Along P z) (hd : (A F b n).Diagonal m) :
    Along P (z * m) := by
  obtain ⟨Q, hQ⟩ := transversal (z * m)
  have hh (i j) (hne : (A F b n).read (z * m) i j ≠ 0) : P j = i := by
    obtain ⟨i, rfl⟩ := P.surjective i
    by_contra h'
    rw [h.mul_left, hd i j (fun e => h' (congrArg P e.symm)), mul_zero] at hne
    exact hne rfl
  intro i j
  refine ⟨hh i j, fun e => ?_⟩
  rw [← e, hh _ _ (hQ j)]
  exact hQ _

theorem allows (F : PadicField.{u} p) (b : Family) (a : Signed n) : (A F b n).Allows a := by
  intro he; cases b <;> cases he

variable (ht : (A F b n).Transport (level b c) (level b d) (D F b c) (D F b d))
include ht

theorem lift_of_relative (hr : (level b c).Relative (level b d) a) :
    ∃ z : G F b n, (A F b n).read z = matrix (kind b) F.Carrier a ∧ Based c d z := by
  obtain ⟨z, hz, hc, _⟩ := ht a (allows _ _ _) hr
  exact ⟨z, hz, based_of_ordered hc (along_matrix hz) (relative_order hr)⟩

theorem carries_of_factors (hf : Factors c d g a) : Carries c d g := by
  obtain ⟨_, hr, m, hm, he⟩ := hf
  obtain ⟨z, hz, hc⟩ := lift_of_relative ht hr
  rw [← hz, ← read_mul] at he
  rw [read_inj he]
  exact carries_mul hc.1 hm

theorem based_of_factors (hf : DiagFactors c d g a) : Based c d g := by
  have hc := carries_of_factors ht hf.factors
  obtain ⟨_, hr, m, _, hd, he⟩ := hf
  obtain ⟨z, hz, _⟩ := lift_of_relative ht hr
  rw [← hz, ← read_mul] at he
  apply based_of_ordered hc (P := perm (not_linear b) a) _ (relative_order hr)
  rw [read_inj he]
  exact (along_matrix hz).mul_diag hd

theorem classify (hg : Carries c d g) :
    ∃ a, Factors c d g a ∧ (Based c d g → DiagFactors c d g a) ∧
      ∀ w, Factors c d g w → w = a := by
  obtain ⟨P, hp⟩ := transversal g
  obtain ⟨hs, hr⟩ := support hg
  have eq (i j) := hs _ _ _ _ (hp i) (hp j)
  obtain ⟨Q, ho, he⟩ := sort _ _ P eq
  have eq' (i j) : lab b c i = lab b c j ↔ lab b d (Q i) = lab b d (Q j) := by
    rw [he, he]; exact eq i j
  have rev : ∀ i, Q i.rev = (Q i).rev := by
    refine ordered_rev (selfDual _ _) (selfDual _ _) ho eq' fun i => ?_
    rw [he, he]; exact hr _ _ _ (hp i) (hp i.rev)
  obtain ⟨a, ha⟩ := signed_of_rev Q rev
  have row_eq : row (kind b) a = Q := funext ha
  have rel : (level b c).Relative (level b d) a :=
    relative_of_order (by rw [row_eq]; exact ho) (by rw [row_eq]; exact eq')
  obtain ⟨z, hz, _⟩ := lift_of_relative ht rel
  have hz' : Along Q z := by
    have H : perm (not_linear b) a = Q := Equiv.ext ha
    rw [← H]; exact along_matrix hz
  let m := z⁻¹ * g
  have eg : g = z * m := by simp [m]
  have ef : (A F b n).read g = matrix (kind b) F.Carrier a * (A F b n).read m := by
    rw [← hz, ← read_mul, ← eg]
  have nz (i j) (hij : (A F b n).read m i j ≠ 0) : (A F b n).read g (Q i) j ≠ 0 := by
    rw [eg, hz'.mul_left]
    exact mul_ne_zero ((hz' _ _).mpr rfl) hij
  have hm : m ∈ M F b c := by
    apply (mem m).mpr
    intro i j hne
    by_contra hn
    exact hne ((hs _ _ _ _ (hp i) (nz i j hn)).mpr (he i).symm)
  refine ⟨a, ⟨allows _ _ _, rel, m, hm, ef⟩, ?_, ?_⟩
  · intro hb
    have hP := along_of_based hb hp
    have e : Q = P := ordered_unique (ordered_of_based hb hP) ho eq he
    refine ⟨allows _ _ _, rel, m, hm, ?_, ef⟩
    intro i j hne
    by_contra hn
    exact hne (P.injective ((DFunLike.congr_fun e i).symm.trans ((hP _ _).mp (nz i j hn)).symm))
  · rintro w ⟨_, hw, x, hx, ex⟩
    obtain ⟨v, hv, _⟩ := lift_of_relative ht hw
    have hV := along_matrix hv
    rw [← hv, ← read_mul] at ex
    have V : perm (not_linear b) w = Q := by
      refine ordered_unique ho (relative_order hw) eq' fun i => ?_
      obtain ⟨j, hj⟩ := P.surjective (perm (not_linear b) w i)
      have hn := hp j
      rw [ex, hj, hV.mul_left] at hn
      have hlabel : lab b c i = lab b c j := by
        by_contra hne
        exact hn (by rw [(mem x).mp hx _ _ hne, mul_zero])
      rw [he, ← hj]
      exact ((eq i j).mp hlabel).symm
    exact signed_injective b fun i => (DFunLike.congr_fun V i).trans (ha i).symm

theorem weylRange : (A F b n).WeylRange (level b c) (level b d) (D F b c) (D F b d) := by
  refine ⟨fun g => ⟨?_, ?_⟩, (fun _ _ hr => lift_of_relative ht hr), fun g => ⟨?_, ?_⟩⟩
  · intro hg
    obtain ⟨a, ha, _, hu⟩ := classify ht hg
    exact ⟨a, ha, hu⟩
  · rintro ⟨a, ha, _⟩
    exact carries_of_factors ht ha
  · intro hg
    obtain ⟨a, _, ha, hu⟩ := classify ht hg.1
    exact ⟨a, ha hg, fun w hw => hu w (DiagFactors.factors hw)⟩
  · rintro ⟨a, ha, _⟩
    exact based_of_factors ht ha


omit ht
/-! ### Rationality of the prescribed representatives -/

section MatrixLift

open SelfDualBlocks

variable (K : Type u) [Field K] [CharZero K]

theorem leading_ne (a : Signed n) (i : Fin n) : leading k K a i ≠ 0 := by
  unfold leading
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  cases k <;> cases a.flip i <;> norm_num

theorem coeff_ne (k : Kind) (a : Signed n) (i : Coord k n) : coeff k K a i ≠ 0 := by
  rcases coord_cases _ i with ⟨i, rfl⟩ | ⟨h, i, rfl⟩ | ⟨hi, hi'⟩
  · rw [coeff_left]; exact leading_ne K _ _
  · rw [coeff_rev_left _ _ h]
    exact mul_ne_zero (by split <;> simp) (inv_ne_zero (leading_ne _ _ _))
  · rw [coeff_middle _ _ _ _ hi hi']; simp

def scalar (k : Kind) (a : Signed n) (i : Coord k n) : Kˣ :=
  Units.mk0 (coeff k K a i) (coeff_ne K k a i)

theorem rev_perm (b : Family) (a : Signed n) (i : I b n) :
    perm (not_linear b) a i.rev = (perm (not_linear b) a i).rev := by
  change row _ _ i.rev = (row _ _ i).rev
  rcases coord_cases _ i with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨hi, hi'⟩
  · rw [row_rev_left _ (not_linear b), row_left]; split <;> simp
  · rw [Fin.rev_rev, row_rev_left _ hk, row_left]; split <;> simp
  · rw [mid_fixed i hi hi', row_middle _ _ _ hi hi', mid_fixed i hi hi']

def gramEntry (b : Family) (i : I b n) : K := if b = .sp ∧ n ≤ i.val then -1 else 1

theorem paired_coeff (b : Family) (a : Signed n) (i : I b n) :
    coeff (kind b) K a i * coeff (kind b) K a i.rev * gramEntry K b (row (kind b) a i) =
      gramEntry K b i := by
  have h₁ (i : Fin n) : gramEntry K b (left (kind b) i) = 1 := by
    simp [gramEntry, left, not_le.mpr i.isLt]
  have h₂ (i : Fin n) : gramEntry K b (left (kind b) i).rev = if b = .sp then -1 else 1 := by
    simp only [gramEntry, not_lt.mp (rev_left_not_lt _ (not_linear b) i), and_true]
  rcases coord_cases _ i with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨hi, hi'⟩
  · rw [row_left, coeff_left, coeff_rev_left _ _ (not_linear b), h₁]
    have h := leading_ne (k := kind b) K a i
    cases hf : a.flip i <;> simp only [Bool.false_eq_true, ↓reduceIte, h₁, h₂] <;>
      cases b <;> simp [kind] at * <;> exact mul_inv_cancel₀ h
  · rw [Fin.rev_rev, row_rev_left _ hk, coeff_left, coeff_rev_left _ _ hk, h₂]
    have h := leading_ne (k := kind b) K a i
    cases hf : a.flip i <;> simp only [Bool.false_eq_true, ↓reduceIte, h₁, h₂] <;>
      cases b <;> simp [kind] at * <;> exact inv_mul_cancel₀ h
  · rw [mid_fixed i hi hi', row_middle _ _ _ hi hi', coeff_middle _ _ _ _ hi hi', ← mul_pow]
    simp

def oddMid (n : ℕ) : Coord .odd n := ⟨n, by simp [Kind.dim]; omega⟩

theorem oddMid_rev (n : ℕ) : (oddMid n).rev = oddMid n := by
  rw [Fin.ext_iff, Fin.val_rev]; simp [oddMid, Kind.dim]; omega

def oddLoc : (Fin n × Bool) ⊕ Unit → Coord .odd n
  | .inl (i, false) => left .odd i
  | .inl (i, true) => (left .odd i).rev
  | .inr _ => oddMid n

def oddEquiv (n : ℕ) : (Fin n × Bool) ⊕ Unit ≃ Coord .odd n := by
  refine Equiv.ofBijective oddLoc ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i
    rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨_, j, rfl⟩ | ⟨hi, hi'⟩
    · exact ⟨.inl (j, false), rfl⟩
    · exact ⟨.inl (j, true), rfl⟩
    · refine ⟨.inr (), Fin.ext ?_⟩
      change n = i.val
      have hu : i.val < 2 * n + 1 := i.isLt
      rw [Fin.val_rev] at hi'; simp only [Kind.dim] at hi'; omega
  · simp [Coord, Kind.dim, Fintype.card_sum, Fintype.card_prod, mul_comm]

/-- Each permutation of pairs occurs twice and each flip is one transposition. -/
theorem sign_odd (a : Signed n) :
    Equiv.Perm.sign (perm (not_linear .oddSO) a) = (-1) ^ a.flips.card := by
  let s : Fin n → Equiv.Perm Bool := fun i => if a.flip i then Equiv.swap false true else 1
  let P : Equiv.Perm (Fin n × Bool) :=
    Equiv.prodCongrLeft (fun _ : Bool => a.perm) * Equiv.prodCongrRight s
  have h : Equiv.Perm.sign (Equiv.sumCongr P (1 : Equiv.Perm Unit)) =
      Equiv.Perm.sign (perm (not_linear .oddSO) a) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ (oddEquiv n)
    rintro (⟨i, t⟩ | u)
    · change oddLoc (.inl (a.perm i, s i t)) = row .odd a (oddLoc (.inl (i, t)))
      cases t <;> cases hi : a.flip i <;>
        simp [s, hi, oddLoc, row_left, row_rev_left .odd (by decide)]
    · change oddMid n = row .odd a (oddMid n)
      exact (row_middle _ _ _ (lt_irrefl n) (by rw [oddMid_rev]; exact lt_irrefl n)).symm
  rw [← h, Equiv.Perm.sign_sumCongr, map_one, mul_one]
  unfold P
  rw [map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]
  have he (i : Fin n) : Equiv.Perm.sign (s i) = if a.flip i then -1 else 1 := by
    unfold s; split <;> simp [Equiv.Perm.sign_swap (show false ≠ true by decide)]
  simp only [he, ← Finset.prod_filter, Finset.prod_const, Signed.flips]

theorem prod_coeff_odd (a : Signed n) :
    ∏ i, coeff .odd K a i = (-1 : K) ^ a.flips.card := by
  rw [← Equiv.prod_comp (oddEquiv n), Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hex : (∏ i : Fin n, ∏ t : Bool, coeff .odd K a (oddEquiv n (.inl (i, t)))) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.prod_bool]
    change coeff .odd K a (left .odd i).rev * coeff .odd K a (left .odd i) = 1
    rw [coeff_rev_left _ _ (by decide), coeff_left]
    simp [inv_mul_cancel₀ (leading_ne K a i)]
  rw [hex, one_mul, Fintype.prod_unique]
  exact coeff_middle _ _ _ (oddMid n) (lt_irrefl n) (by rw [oddMid_rev]; exact lt_irrefl n)

theorem det_odd (a : Signed n) :
    (monomial (perm (not_linear .oddSO) a) (scalar K (kind .oddSO) a)).val.det = 1 := by
  rw [det_monomial, sign_odd]
  change (↑(↑((-1 : ℤˣ) ^ a.flips.card) : ℤ) : K) * (∏ i, coeff .odd K a i) = 1
  rw [prod_coeff_odd]
  push_cast
  rw [← mul_pow]; simp

theorem monomial_eq (b : Family) (a : Signed n) :
    (monomial (perm (not_linear b) a) (scalar K (kind b) a)).val = matrix (kind b) K a := by
  ext i j
  rw [monomial_apply, matrix]
  change (if i = row (kind b) a j then coeff (kind b) K a j else 0) = _
  simp only [eq_comm]

theorem isometry (b : Family) (a : Signed n) :
    let g := monomial (perm (not_linear b) a) (scalar K (kind b) a)
    let J := Matrix.of fun i j : I b n => if j = i.rev then gramEntry K b i else 0
    g.valᵀ * J * g.val = J :=
  monomial_transpose_mul_mul _ _ (gramEntry K b) (rev_perm b a) (paired_coeff K b a)

end MatrixLift

/-- The explicit representative is a rational point even before imposing the
conditions on the two flags. -/
theorem rational (F : PadicField.{u} p) (b : Family) (a : Signed n) :
    ∃ z : G F b n, (A F b n).read z = matrix (kind b) F.Carrier a := by
  cases b
  · refine ⟨⟨SelfDualBlocks.monomial (perm (not_linear .sp) a) (scalar F.Carrier .symplectic a),
        isometry F.Carrier .sp a, ?_⟩, monomial_eq F.Carrier .sp a⟩
    exact Subgroup.mem_top _
  · refine ⟨⟨SelfDualBlocks.monomial (perm (not_linear .oddSO) a) (scalar F.Carrier .odd a),
        isometry F.Carrier .oddSO a, ?_⟩, monomial_eq F.Carrier .oddSO a⟩
    apply Units.ext
    exact det_odd F.Carrier a

theorem relative_inverse (h : (level b c).Relative (level b d) a) :
    (level b d).Relative (level b c) a.inverse := by
  refine ⟨valid (not_linear b) _, fun x => ?_, ?_⟩
  · change a.inverse.act ((Signed.identity n).act x) = (Signed.identity n).act _
    rw [id_act, id_act]
  · rw [← h.2.2, Finset.image_image]
    simp only [Function.comp_def, inv_act, Finset.image_id']

theorem relative_labels (h : (level b c).Relative (level b d) a) (i j : I b n)
    (he : lab b c i = lab b c j) : lab b d (row (kind b) a i) = lab b d (row (kind b) a j) := by
  have aux (x y : I b n) (hlt : x < y) (he : lab b c x = lab b c y) :
      lab b d (row (kind b) a x) = lab b d (row (kind b) a y) := by
    obtain ⟨r, hr, ht⟩ := pair_coroot hlt
    have hm := (ht.mem (.inl hr) c).mpr ⟨he, hlt⟩
    exact (((ht.act a).mem (Coroot.act_sign h.1 hr) d).mp (h.act_mem_pos_iff.mpr hm)).1
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact aux i j hlt he
  · rfl
  · exact (aux j i hgt he.symm).symm

theorem carries_matrix (h : (level b c).Relative (level b d) a)
    (he : (A F b n).read g = matrix (kind b) F.Carrier a) : Carries c d g := by
  let P := perm (not_linear b) a
  have hl (i j : I b n) : lab b c i = lab b c j ↔ lab b d (P i) = lab b d (P j) := by
    refine ⟨relative_labels h i j, fun hh => ?_⟩
    have hh' := relative_labels (relative_inverse h) _ _ hh
    change lab b c (P.symm (P i)) = lab b c (P.symm (P j)) at hh'
    simpa only [Equiv.symm_apply_apply] using hh'
  intro m
  change m ∈ M F b c ↔ g * m * g⁻¹ ∈ M F b d
  rw [mem, mem]
  constructor
  · intro hm i j hij
    obtain ⟨i, rfl⟩ := P.surjective i
    obtain ⟨j, rfl⟩ := P.surjective j
    exact ((along_matrix he).conj m i j).mpr (hm i j (mt (hl i j).mp hij))
  · intro hm i j hij
    exact ((along_matrix he).conj m i j).mp (hm _ _ (mt (hl i j).mpr hij))

theorem transport (F : PadicField.{u} p) (b : Family) (c d : Cuts n) :
    (A F b n).Transport (level b c) (level b d) (D F b c) (D F b d) := by
  intro a _ hr
  obtain ⟨z, hz⟩ := rational F b a
  have hc := carries_matrix hr hz
  refine ⟨z, hz, hc, ?_, ?_⟩
  · have h : kind b ≠ .even := by cases b <;> decide
    simp [A, frame, outside, h]
  · refine iff_of_true ?_ ⟨hr, rfl, by simp [level]⟩
    simpa only [Carries, Frame.CarriesConnected, A, frame, inf_top_eq, Frame.Carries] using hc

end Transporter

/-- The connected and Borel-pair transporters in split types B and C. -/
theorem classification : ClassificationStatement.{u} := by
  intro p _ F b n c d
  exact Transporter.weylRange (Transporter.transport F b c d)

end Langlands.Endoscopy.ClassicalTits.BC
