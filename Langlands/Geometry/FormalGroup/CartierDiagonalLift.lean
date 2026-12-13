import Langlands.Geometry.FormalGroup.CartierCovectorDiagonals
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Lifting a field covector along one diagonal -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries.Diagonal
open WittCovector
open WittVector (teichmuller)

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p
local notation "E" => EventuallyZero p k k
local notation "c" => WittCovector.coeff p k k

section Witt
variable {R : Type u} [CommRing R] [CharP R p]

omit [CharP R p] in
private theorem join_coeff (x : WittVector p R) (a : R) (i : ℕ) :
    (teichmuller p a + WittVector.verschiebung x).coeff (i+1) = x.coeff i := by
  rw [WittVector.coeff_add_of_disjoint _ _ _ (by
    intro j
    cases j with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ j => exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _))),
    WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _), zero_add,
    WittVector.verschiebung_coeff_add_one]

theorem mul_teich_coeff (x : WittVector p R) (a : R) (i : ℕ) :
    (x * teichmuller p a).coeff i = x.coeff i * a ^ (p^i) := by
  induction i generalizing x a with
  | zero => rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ i ih =>
    let t := WittVector.mk p fun j => x.coeff (j+1)
    have he : x = teichmuller p (x.coeff 0) + WittVector.verschiebung t := by
      ext1 j
      cases j with
      | zero => simp [WittVector.add_coeff_zero]
      | succ j => rw [join_coeff]; rfl
    conv_lhs => rw [he]
    rw [add_mul, ← map_mul, ← WittVector.verschiebung_mul_frobenius,
      WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, join_coeff, ih]
    change x.coeff (i+1) * (a^p)^(p^i) = _
    rw [← pow_mul, pow_succ']
end Witt

omit [CharP k p] [PerfectRing k p] in
private theorem term_pow (i j : ℕ) :
    term p (i+j) (1 : k) ^ (p^j) = term p i (1 : k) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, pow_succ', pow_mul, term_pow_succ, one_pow, ih]

omit [CharP k p] [PerfectRing k p] in
private theorem term_pow_large (i j : ℕ) (h : i < j) :
    term p i (1 : k) ^ (p^j) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from h)
  rw [pow_add, pow_mul, pow_succ, pow_mul, show term p i (1 : k) ^ (p^i) = term p 0 (1 : k) by
    simpa using term_pow (p := p) (k := k) 0 i, term_pow_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-- Read a Witt vector as a field covector in the window ending at `m`. -/
def window (m : ℕ) : WittVector p k →+ EventuallyZero p k k where
  toFun x := ofStage p k k m (WittVector.truncate (m+1) x)
  map_zero' := by rw [map_zero]; exact map_zero (ofStage p k k m)
  map_add' x y := by rw [map_add]; exact map_add (ofStage p k k m) _ _

theorem window_coeff (m : ℕ) (x : WittVector p k) (t : ℕ) :
    c (window m x) t = if t ≤ m then x.coeff (m-t) else 0 := by
  refine (coeff_ofStage p k k m (WittVector.truncate (m+1) x) t).trans ?_
  split
  · exact WittVector.coeff_truncate x _
  · rfl

/-- Scale each successive field entry by a successive p-th root and pad by `j` zeros. -/
def lift (i j : ℕ) (x : E) : Full p (C p k) := by
  refine ⟨fun l => if j ≤ l then term p (i+(l-j)) (c x (l-j)) else 0, ?_⟩
  obtain ⟨m, hm⟩ := coeff_eventuallyZero p k k x
  refine ⟨⟨⊥, j+m+1, 0, by simp⟩, fun t ht => ?_⟩
  change j+m+1 ≤ t at ht
  exact Ideal.mem_bot.mpr (by simp [hm (t-j) (by omega)])

theorem lift_coeff (i j : ℕ) (x : E) (l : ℕ) :
    (lift i j x).coeff l = if j ≤ l then term p (i+(l-j)) (c x (l-j)) else 0 := rfl

theorem lift_window (i j : ℕ) (h : i = 0 ∨ j = 0) (m : ℕ) (x : WittVector p k) :
    lift i j (window m x) = reverseWindow k (j+m)
      (WittVector.map (algebraMap k (C p k)) x * teichmuller p (term p (i+m) 1)) := by
  apply Full.ext
  intro t
  rw [lift_coeff, window_coeff, reverseWindow_coeff, mul_teich_coeff, WittVector.map_coeff]
  by_cases ht : j ≤ t
  · rw [ite_eq_left ht]
    by_cases hm : t ≤ j+m
    · rw [ite_eq_left hm, ite_eq_left (show t-j ≤ m by omega),
        show i+m = i+(t-j)+(j+m-t) by omega, term_pow, term_factor p _ (x.coeff _),
        show m-(t-j) = j+m-t by omega, mul_comm]
    · rw [ite_eq_right hm, ite_eq_right (show ¬t-j ≤ m by omega), term_zero]
  · rw [ite_eq_right ht, ite_eq_left (show t ≤ j+m by omega), term_pow_large _ _ (by omega), mul_zero]

theorem exists_window {m : ℕ} (x : E) (h : ∀ t > m, c x t = 0) :
    ∃ w : W k, window m w = x := by
  refine ⟨WittVector.mk p (fun t => c x (m-t)), WittCovector.ext p k k (fun t => ?_)⟩
  rw [window_coeff]
  split
  · change c x (m-(m-t)) = _
    rw [show m-(m-t) = t by omega]
  · exact (h t (by omega)).symm

theorem lift_add (i j : ℕ) (h : i = 0 ∨ j = 0) (x y : E) :
    lift i j (x + y) = lift i j x + lift i j y := by
  obtain ⟨m, hm⟩ := coeff_eventuallyZero p k k x
  obtain ⟨n, hn⟩ := coeff_eventuallyZero p k k y
  obtain ⟨w, rfl⟩ := exists_window (m := m+n) x (fun t ht => hm t (by omega))
  obtain ⟨v, rfl⟩ := exists_window (m := m+n) y (fun t ht => hn t (by omega))
  rw [← map_add, lift_window i j h, lift_window i j h, lift_window i j h,
    map_add, add_mul, map_add]

theorem smul_reverseWindow {R : Type u} [CommRing R] [CharP R p] [Algebra k R]
    (m : ℕ) (a : W k) (w : W R) :
    a • reverseWindow k m w = reverseWindow k m
      (WittVector.map (algebraMap k R) (inverseFrobeniusIter p k m a) * w) := by
  refine ((Full.ofEventuallyZeroLinear.comp (ofStage p k R m)).map_smul a
    (WittVector.truncate (m+1) w)).symm.trans ?_
  exact congrArg (Full.ofEventuallyZeroLinear.comp (ofStage p k R m))
    (map_mul (WittVector.truncate (m+1))
      (WittVector.map (algebraMap k R) (inverseFrobeniusIter p k m a)) w).symm

theorem smul_window (m : ℕ) (a w : W k) :
    a • window m w = window m (inverseFrobeniusIter p k m a * w) := by
  have he : WittVector.map (algebraMap k k) (inverseFrobeniusIter p k m a) =
      inverseFrobeniusIter p k m a := by
    change WittVector.map (RingHom.id k) _ = _
    rw [WittVector.map_id]; rfl
  rw [← he]
  refine ((ofStage p k k m).map_smul a (WittVector.truncate (m+1) w)).symm.trans ?_
  exact congrArg (ofStage p k k m) (map_mul (WittVector.truncate (m+1))
    (WittVector.map (algebraMap k k) (inverseFrobeniusIter p k m a)) w).symm

theorem twist_add (i j : ℕ) (a : W k) :
    inverseFrobeniusIter p k (i+j) a =
      inverseFrobeniusIter p k j (inverseFrobeniusIter p k i a) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (WittVector.frobeniusEquiv p k).symm ih

theorem lift_smul (i j : ℕ) (h : i = 0 ∨ j = 0) (a : W k) (x : E) :
    lift i j (inverseFrobeniusIter p k j a • x) = a • lift i j x := by
  obtain ⟨m, hm⟩ := coeff_eventuallyZero p k k x
  obtain ⟨w, rfl⟩ := exists_window x hm
  rw [smul_window, lift_window i j h, lift_window i j h, smul_reverseWindow,
    twist_add, map_mul (WittVector.map (algebraMap k (C p k))), mul_assoc]

end Langlands.DieudonneCovectors.CartierSeries.Diagonal
