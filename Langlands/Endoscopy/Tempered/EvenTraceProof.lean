import Langlands.Endoscopy.Tempered.EvenTraceStatement
import Langlands.Endoscopy.Tempered.TraceCartanProof

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open Tempered Tempered.TraceCartan
open scoped _root_.Matrix

namespace Trace
variable {F : Type} [Field F] {d : Fˣ} {m : ℕ}

private abbrev Mat (m : ℕ) (F : Type) := Matrix (Index m) (Index m) F

private def opp : Index m → Index m
  | .inl (some i) => .inr (some i)
  | .inr (some i) => .inl (some i)
  | .inl none => .inl none
  | .inr none => .inr none

private theorem opp_opp (i : Index m) : opp (opp i) = i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private def wt (d : Fˣ) : Index m → F
  | .inl (some _) => 1
  | .inr (some _) => 1
  | .inl none => 2
  | .inr none => -2 * d.val

private theorem wt_opp (i : Index m) : wt d (opp i) = wt d i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private theorem wt_ne [CharZero F] (i : Index m) : wt d i ≠ 0 := by
  rcases i with (_ | i) | (_ | i) <;> simp [wt]

private theorem gram_row (i j : Index m) : gram m d i j = if j = opp i then wt d i else 0 := by
  change pairing m d _ _ = _
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [pairing, Pi.single_apply, wt, opp, eq_comm]

private theorem gram_col (i j : Index m) : gram m d i j = if i = opp j then wt d j else 0 := by
  rw [gram_row]
  by_cases h : j = opp i
  · subst j; simp [opp_opp, wt_opp]
  · have h' : i ≠ opp j := fun he => h (by rw [he, opp_opp])
    simp [h, h']

private theorem mem (X : Mat m F) : X ∈ lieSpace m d ↔ ∀ i j,
    X i j * wt d i + wt d j * X (opp j) (opp i) = 0 := by
  have he (i j : Index m) : (Xᵀ * gram m d + gram m d * X) j (opp i) =
      X i j * wt d i + wt d j * X (opp j) (opp i) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      gram_col _ (opp i), gram_row j, opp_opp, wt_opp, mul_ite, ite_mul, zero_mul, mul_zero]
    simp
  change Xᵀ * gram m d + gram m d * X = 0 ↔ _
  constructor
  · intro h i j; rw [← he, h]; rfl
  · intro h
    ext j k
    simpa [opp_opp] using (he (opp k) j).trans (h (opp k) j)

private def test (d : Fˣ) (i j : Index m) : Mat m F :=
  Matrix.single j i (wt d i) - Matrix.single (opp i) (opp j) (wt d j)

private theorem test_mem (i j : Index m) : test d i j ∈ lieSpace m d := by
  rw [mem]
  intro k l
  have e (x y : Index m) : x = opp y ↔ opp x = y :=
    ⟨fun h => by rw [h, opp_opp], fun h => by rw [← h, opp_opp]⟩
  have e' (x y : Index m) : opp x = opp y ↔ x = y := Function.Involutive.injective opp_opp |>.eq_iff
  simp only [test, Matrix.sub_apply, Matrix.single_apply, e', e j l, e i k]
  simp only [show (opp j = l ∧ opp i = k) ↔ (opp i = k ∧ opp j = l) from and_comm,
    show (i = l ∧ j = k) ↔ (j = k ∧ i = l) from and_comm]
  split_ifs with h h' h'
  · rw [← h.1, ← h.2, show wt d j = wt d i by rw [h.1, ← h'.1, wt_opp]]; ring
  · rw [← h.1, ← h.2]; ring
  · rw [← h'.1, ← h'.2, wt_opp, wt_opp]; ring
  · ring

private theorem sep [CharZero F] : (lieTrace m d).SeparatingLeft := by
  intro X h
  apply Subtype.ext
  ext i j
  have he : Matrix.trace (X.val * test d i j) = 0 := h ⟨_, test_mem i j⟩
  rw [Matrix.trace_mul_comm, test, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_single_mul, Matrix.trace_single_mul, smul_eq_mul, smul_eq_mul] at he
  have hx := (mem X.val).mp X.property i j
  change X.val i j = 0
  apply (mul_eq_zero.mp (show X.val i j * wt d i = 0 by linear_combination (he + hx)/2)).resolve_right
  exact wt_ne i

private def level : Index m → ℤ
  | .inl (some i) => i.val + 1
  | .inr (some i) => -(i.val + 1 : ℤ)
  | .inl none => 0
  | .inr none => 0

private theorem level_opp (i : Index m) : level (opp i) = -level i := by
  rcases i with (_ | i) | (_ | i) <;> simp [level, opp]

private def flip : Index m → Index m
  | .inl (some i) => .inl (some i)
  | .inr (some i) => .inr (some i)
  | .inl none => .inr none
  | .inr none => .inl none

private theorem level_flip (i : Index m) : level (flip i) = level i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private theorem flip_flip (i : Index m) : flip (flip i) = i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private abbrev T (m : ℕ) (d : Fˣ) := Blocks d m 0 1 0

private def coeff (x : T m d) : Index m → F
  | .inl (some i) => x.1 i
  | .inr (some i) => -x.1 i
  | .inl none => d.val * (x.2.2.1 0).val.im
  | .inr none => (x.2.2.1 0).val.im

private def tor (x : T m d) : Mat m F :=
  Matrix.of fun i j => if flip i = j then coeff x i else 0

private theorem tor_lie (x : T m d) : tor x ∈ lieSpace m d := by
  rw [mem]
  intro i j
  have hf : flip (opp j) = opp i ↔ flip i = j := by
    have h : flip (opp j) = opp (flip j) := by rcases j with (_ | j) | (_ | j) <;> rfl
    rw [h, (Function.Involutive.injective opp_opp).eq_iff]
    exact ⟨fun he => by rw [← he, flip_flip], fun he => by rw [← he, flip_flip]⟩
  simp only [tor, Matrix.of_apply, hf]
  by_cases h : flip i = j
  · subst j
    rcases i with (_ | i) | (_ | i) <;> simp [flip, wt, coeff, opp] <;> ring
  · simp [h]

private theorem tor_zero (x : T m d) {i j : Index m} (h : level i ≠ level j) : tor x i j = 0 := by
  exact ite_eq_right (fun he => h (by rw [← he, level_flip]))

private theorem tor_add (x y : T m d) : tor (x + y) = tor x + tor y := by
  ext i j
  rcases i with (_ | i) | (_ | i) <;> simp [tor, coeff, mul_add, add_comm] <;> split <;> simp

private theorem tor_smul (c : F) (x : T m d) : tor (c • x) = c • tor x := by
  ext i j
  rcases i with (_ | i) | (_ | i) <;> simp [tor, coeff, mul_ite]
  split <;> ring

variable [CharZero F]

private theorem re_zero (z : TraceZero d) : z.val.re = 0 := by
  have h := LinearMap.mem_ker.mp z.property
  rw [trace_apply] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private theorem tor_trace (x y : T m d) :
    Matrix.trace (tor x * tor y) = TraceCartan.pairing d x y := by
  have h (i : Index m) : (tor x * tor y) i i = coeff x i * coeff y (flip i) := by
    simp only [Matrix.mul_apply, tor, Matrix.of_apply, ite_mul, zero_mul]
    simp [flip_flip]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h, Fintype.sum_sum_type, Fintype.sum_option]
  simp [coeff, flip, TraceCartan.pairing, trace_apply, re_zero]
  ring

private def read (X : lieSpace m d) : T m d :=
  ⟨fun i => X.val (.inl (some i)) (.inl (some i)), 0,
    fun _ => ⟨⟨0, X.val (.inr none) (.inl none)⟩,
      LinearMap.mem_ker.mpr (by rw [trace_apply]; exact mul_zero _)⟩, 0⟩

private theorem read_tor (X : lieSpace m d) (i j : Index m) (h : level i = level j) :
    tor (read X) i j = X.val i j := by
  have he := (mem X.val).mp X.property i j
  have hc (k : Index m) (hk : opp k = k) : X.val k k = 0 := by
    have ht := (mem X.val).mp X.property k k
    rw [hk] at ht
    exact (mul_eq_zero.mp (show X.val k k * wt d k = 0 by linear_combination ht/2)).resolve_right
      (wt_ne k)
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp only [level] at h <;> try omega
  · exact (hc (.inl none) rfl).symm
  · change d.val * X.val (.inr none) (.inl none) = _
    simp only [opp, wt] at he
    linear_combination -he/2
  · have hij : i = j := by omega
    subst j
    simp [tor, coeff, flip, read]
  · rfl
  · exact (hc (.inr none) rfl).symm
  · have hij : i = j := by omega
    subst j
    simp [tor, coeff, flip, read]
    simp only [wt, opp] at he
    linear_combination -he

private def strict (r : Index m → Index m → Prop) (d : Fˣ) :
    Submodule F (lieSpace m d) where
  carrier := {X | ∀ i j, ¬ r i j → X.val i j = 0}
  zero_mem' := by intro i j _; rfl
  add_mem' {X Y} hx hy := by
    intro i j h
    change X.val i j + Y.val i j = 0
    rw [hx i j h, hy i j h, add_zero]
  smul_mem' c X hx := by
    intro i j h
    change c • X.val i j = 0
    rw [hx i j h, smul_zero]

private def project (r : Index m → Index m → Prop) [DecidableRel r]
    (hr : ∀ i j, r (opp j) (opp i) ↔ r i j) (X : lieSpace m d) : strict r d :=
  ⟨⟨Matrix.of fun i j => if r i j then X.val i j else 0, by
    rw [mem]
    intro i j
    have h := (mem X.val).mp X.property i j
    by_cases hij : r i j <;> simp [hr, hij] at h ⊢
    exact h⟩, by
    intro i j h
    exact ite_eq_right h⟩

private abbrev U (m : ℕ) (d : Fˣ) := strict (m := m) (fun i j => level i < level j) d
private abbrev W (m : ℕ) (d : Fˣ) := strict (m := m) (fun i j => level i > level j) d

private def assemble (m : ℕ) (d : Fˣ) : (T m d × U m d × W m d) →ₗ[F] lieSpace m d where
  toFun x := (⟨tor x.1, tor_lie x.1⟩ : lieSpace m d) + x.2.1.val + x.2.2.val
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, tor_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Submodule.coe_add,
      tor_smul, RingHom.id_apply, smul_add]

omit [CharZero F] in
private theorem at_entry (x : T m d × U m d × W m d) (i j : Index m) :
    (assemble m d x).val i j = tor x.1 i j + x.2.1.val.val i j + x.2.2.val.val i j := rfl

private theorem inject (m : ℕ) (d : Fˣ) : Function.Injective (assemble m d) := by
  suffices hz : ∀ x, assemble m d x = 0 → x = 0 by
    intro x y h
    apply sub_eq_zero.mp
    exact hz (x - y) ((map_sub (assemble m d) x y).trans (sub_eq_zero.mpr h))
  intro x hx
  have h (i j : Index m) := at_entry x i j
  simp only [hx, Submodule.coe_zero, Matrix.zero_apply] at h
  have ht (i : Index m) : coeff x.1 i = 0 := by
    have he := h i (flip i)
    have hl : ¬level i < level (flip i) := by rw [level_flip]; exact lt_irrefl _
    have hr : ¬level i > level (flip i) := by rw [level_flip]; exact lt_irrefl _
    rw [x.2.1.property _ _ hl, x.2.2.property _ _ hr, add_zero, add_zero] at he
    simpa [tor] using he.symm
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_
    (Subsingleton.elim _ _)))) (Prod.ext ?_ ?_)
  · funext i
    exact ht (.inl (some i))
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    exact QuadraticAlgebra.ext (re_zero _) (ht (.inr none))
  · apply Subtype.ext; apply Subtype.ext; ext i j
    by_cases hij : level i < level j
    · have he := h i j
      rw [tor_zero _ hij.ne, x.2.2.property _ _ hij.not_gt, zero_add, add_zero] at he
      exact he.symm
    · exact x.2.1.property i j hij
  · apply Subtype.ext; apply Subtype.ext; ext i j
    by_cases hij : level j < level i
    · have he := h i j
      rw [tor_zero _ hij.ne', x.2.1.property _ _ hij.not_gt, zero_add, zero_add] at he
      exact he.symm
    · exact x.2.2.property i j hij

private theorem surject : Function.Surjective (assemble m d) := by
  intro X
  let u : U m d := project (fun i j => level i < level j) (by intros; simp [level_opp]) X
  let w : W m d := project (fun i j => level i > level j) (by intros; simp [level_opp]) X
  refine ⟨(read X,u,w), ?_⟩
  apply Subtype.ext
  ext i j
  rw [at_entry]
  change tor (read X) i j + (if level i < level j then X.val i j else 0) +
    (if level i > level j then X.val i j else 0) = X.val i j
  rcases lt_trichotomy (level i) (level j) with h|h|h
  · simp [tor_zero _ h.ne, h, h.not_gt]
  · rw [read_tor X i j h]; simp [h]
  · simp [tor_zero _ h.ne', h, h.not_gt]

private def coords (m : ℕ) (d : Fˣ) :
    (T m d × U m d × W m d) ≃ₗ[F] lieSpace m d :=
  LinearEquiv.ofBijective (assemble m d) ⟨inject m d, surject⟩

private theorem coords_val (x : T m d) (u : U m d) (w : W m d) :
    (coords m d (x,u,w)).val = tor x + u.val.val + w.val.val := rfl

omit [CharZero F] in
private theorem tor_null : tor (0 : T m d) = 0 := by
  have h := tor_add (0 : T m d) 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem upper_pair (u : U m d) (t : T m d) (y : U m d) :
    lieTrace m d (coords m d (0,u,0)) (coords m d (t,y,0)) = 0 := by
  change Matrix.trace ((coords m d (0,u,0)).val * (coords m d (t,y,0)).val) = 0
  rw [coords_val, coords_val, tor_null]
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : level i < level j
  · rw [y.property j i h.not_gt, tor_zero _ h.ne', zero_add, mul_zero]
  · rw [u.property i j h, zero_mul]

private theorem lower_pair (w : W m d) (t : T m d) (r : W m d) :
    lieTrace m d (coords m d (0,0,w)) (coords m d (t,0,r)) = 0 := by
  change Matrix.trace ((coords m d (0,0,w)).val * (coords m d (t,0,r)).val) = 0
  rw [coords_val, coords_val, tor_null]
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : level j < level i
  · rw [r.property j i h.not_gt, tor_zero _ h.ne, zero_add, mul_zero]
  · rw [w.property i j h, zero_mul]

private theorem toral_pair (x y : T m d) :
    lieTrace m d (coords m d (x,0,0)) (coords m d (y,0,0)) = TraceCartan.pairing d x y := by
  change Matrix.trace ((coords m d (x,0,0)).val * (coords m d (y,0,0)).val) = _
  rw [coords_val, coords_val]
  simp only [Submodule.coe_zero, add_zero, tor_trace]

end Trace

open Trace

theorem evenTrace : EvenTraceStatement := by
  intro F _ _ m d
  refine Realizes.blocks (β := lieTrace m d) (U := ↥(U m d)) (W := ↥(W m d))
    d m 0 1 0 (coords m d) ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun x y => Matrix.trace_mul_comm x.val y.val⟩
  · exact sep
  · intro u t y; exact upper_pair u t y
  · intro w t r; exact lower_pair w t r
  · intro x y; exact toral_pair x y

end Langlands.Endoscopy.EvenOrthogonal
