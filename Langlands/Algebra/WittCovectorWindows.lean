import Langlands.Algebra.WittNilpotentHead
import Langlands.Algebra.EventuallyZeroWittCovector
import Mathlib.RingTheory.WittVector.Identities

/-! # Stabilization of the finite windows of Witt covectors -/

open MvPolynomial

noncomputable section

namespace Langlands.WittCovector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "W" => WittVector p

/-- Take the entries from `-n` through zero, in Witt coordinate order. -/
def window (p n : ℕ) (x : ℕ → R) : WittVector p R :=
  WittVector.mk p fun j => if j ≤ n then x (n - j) else 0

omit [Fact p.Prime] in
@[simp]
theorem window_coeff (n : ℕ) (x : ℕ → R) (j : ℕ) :
    (window p n x).coeff j = if j ≤ n then x (n - j) else 0 :=
  rfl

private theorem paddedWindow_coeff (n : ℕ) (x : ℕ → R) {j : ℕ} (hj : j ≠ 0) :
    (WittVector.verschiebung (window p n x)).coeff j = (window p (n + 1) x).coeff j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  simp only [WittVector.verschiebung_coeff_succ, window_coeff, Nat.succ_le_succ_iff,
    Nat.succ_sub_succ_eq_sub]

omit [Fact p.Prime] in
private theorem window_head_mem {I : Ideal R} {N n m : ℕ} (hn : N + m ≤ n + 1)
    {x : ℕ → R} (hx : ∀ i ≥ N, x i ∈ I) {j : ℕ} (hj : j ≤ m) :
    (window p (n + 1) x).coeff j ∈ I := by
  rw [window_coeff, ite_eq_left (show j ≤ n + 1 by omega)]
  exact hx _ (by omega)

private def chooseWindow {k : ℕ} (active : Fin k → Prop) [DecidablePred active]
    (z : Fin k → W R) (u : Fin k → W R) (b : Fin k) : ℕ → R :=
  (if active b then z b else u b).coeff

private theorem peval_window_step {k m j n N : ℕ} (active : Fin k → Prop) [DecidablePred active]
    (I : Ideal R) (hI : I ^ (m + 1) = ⊥) (hn : N + m ≤ n + 1) (hj : m ≤ j)
    (P : MvPolynomial (Fin k × ℕ) ℤ)
    (hP : IsWeightedHomogeneous (coordinateWeight p (fun b => if active b then 1 else 0)) P (p ^ j))
    (x : Fin k → ℕ → R) (hx : ∀ b, active b → ∀ i ≥ N, x b i ∈ I) (z : Fin k → W R) :
    WittVector.peval P (chooseWindow active (fun b => window p (n + 1) (x b)) z) =
      WittVector.peval P (chooseWindow active (fun b => WittVector.verschiebung (window p n (x b))) z) := by
  apply aeval_eq_of_nilpotent_head active (Fact.out : Nat.Prime p).one_lt hj I hI P hP
  · intro i hi
    rcases i with ⟨b, i⟩
    rcases hi with h | h
    · simp [Function.uncurry, chooseWindow, h]
    · by_cases hb : active b
      · simpa only [Function.uncurry, chooseWindow, ite_eq_left hb] using (paddedWindow_coeff n (x b) h).symm
      · simp [Function.uncurry, chooseWindow, hb]
  · intro i hi him
    simpa only [Function.uncurry, chooseWindow, ite_eq_left hi] using
      window_head_mem (p := p) hn (hx i.1 hi) him
  · intro i hi him
    dsimp only [Function.uncurry, chooseWindow]
    rw [ite_eq_left hi]
    by_cases hz : i.2 = 0
    · rw [hz, WittVector.verschiebung_coeff_zero]
      exact I.zero_mem
    · rw [paddedWindow_coeff n (x i.1) hz]
      exact window_head_mem hn (hx i.1 hi) him

/-- A finite-window sum at index `-i`. -/
def addWindow (p : ℕ) [Fact p.Prime] (x y : ℕ → R) (n i : ℕ) : R :=
  (window p n x + window p n y).coeff (n - i)

/-- Finite-window negation evaluated at index `-i`. -/
def negWindow (p : ℕ) [Fact p.Prime] (x : ℕ → R) (n i : ℕ) : R :=
  (-window p n x).coeff (n - i)

/-- Increasing the length of a sum window by one preserves the selected
coordinate once the start lies far enough into the nilpotent tail. -/
theorem addWindow_succ {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : N + m ≤ n + 1) (hi : i + m ≤ n + 1) (hin : i ≤ n)
    {x y : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) (hy : ∀ j ≥ N, y j ∈ I) :
    addWindow p x y (n + 1) i = addWindow p x y n i := by
  let j := n + 1 - i
  have hj : m ≤ j := by dsimp [j]; omega
  have hv := peval_window_step (p := p) (j := j) (fun _ : Fin 2 => True) I hI hn hj
    (WittVector.wittAdd p j) (by simpa only [ite_true, coordinateWeight_one] using wittAdd_weighted (p := p) j)
    ![x, y] (by intro b _; fin_cases b; exact hx; exact hy) (fun _ => 0)
  have hu (e : (ℕ → R) → W R) :
      (fun b : Fin 2 => (e (![x, y] b)).coeff) = ![(e x).coeff, (e y).coeff] := by
    funext b
    fin_cases b <;> simp
  change WittVector.peval _ (fun b => (window p (n + 1) (![x, y] b)).coeff) =
    WittVector.peval _ (fun b => (WittVector.verschiebung (window p n (![x, y] b))).coeff) at hv
  rw [hu (window p (n + 1)), hu (fun t => WittVector.verschiebung (window p n t)),
    ← WittVector.add_coeff, ← WittVector.add_coeff] at hv
  have he : j = n - i + 1 := by dsimp [j]; omega
  change (window p (n + 1) x + window p (n + 1) y).coeff j = _
  rw [hv, ← map_add, he, WittVector.verschiebung_coeff_add_one]
  rfl

/-- Negation has the same adjacent-window stability as addition. -/
theorem negWindow_succ {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : N + m ≤ n + 1) (hi : i + m ≤ n + 1) (hin : i ≤ n)
    {x : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) :
    negWindow p x (n + 1) i = negWindow p x n i := by
  let j := n + 1 - i
  have hj : m ≤ j := by dsimp [j]; omega
  have hv := peval_window_step (p := p) (j := j) (fun _ : Fin 1 => True) I hI hn hj
    (WittVector.wittNeg p j) (by simpa only [ite_true, coordinateWeight_one] using wittNeg_weighted (p := p) j)
    (fun _ => x) (fun _ _ => hx) (fun _ => 0)
  have hu (z : W R) : (fun _ : Fin 1 => z.coeff) = ![z.coeff] := by
    funext b
    fin_cases b
    rfl
  change WittVector.peval _ (fun _ => (window p (n + 1) x).coeff) =
    WittVector.peval _ (fun _ => (WittVector.verschiebung (window p n x)).coeff) at hv
  rw [hu, hu, ← WittVector.neg_coeff, ← WittVector.neg_coeff] at hv
  have he : j = n - i + 1 := by dsimp [j]; omega
  change (-window p (n + 1) x).coeff j = _
  rw [hv, ← map_neg, he, WittVector.verschiebung_coeff_add_one]
  rfl

omit [CommRing R] in
private theorem window_stable {z : ℕ → R} {N i m n : ℕ} (hn : max N i + m ≤ n)
    (hstep : ∀ r, N + m ≤ r + 1 → i + m ≤ r + 1 → i ≤ r → z (r + 1) = z r) :
    z n = z (max N i + m) := by
  have hN := le_max_left N i
  have hi := le_max_right N i
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (hstep n (by omega) (by omega) (by omega)).trans ih

theorem addWindow_stable {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : max N i + m ≤ n) {x y : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) (hy : ∀ j ≥ N, y j ∈ I) :
    addWindow p x y n i = addWindow p x y (max N i + m) i :=
  window_stable (z := fun r => addWindow p x y r i) hn
    fun _ hN hi hir => addWindow_succ hI hN hi hir hx hy

theorem negWindow_stable {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : max N i + m ≤ n) {x : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) :
    negWindow p x n i = negWindow p x (max N i + m) i :=
  window_stable (z := fun r => negWindow p x r i) hn
    fun _ hN hi hir => negWindow_succ hI hN hi hir hx

section Scalar

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p] [Algebra k R] [CharP R p]

private def scalarLift (n : ℕ) (a : W k) : W R :=
  WittVector.map (algebraMap k R) (inverseFrobeniusIter p k n a)

private theorem scalarLift_succ (n : ℕ) (a : W k) :
    WittVector.frobenius (scalarLift (R := R) k (n + 1) a) = scalarLift k n a := by
  let e := WittVector.frobeniusEquiv p k
  let b := inverseFrobeniusIter p k n a
  let f : W k →+* W R := WittVector.map (algebraMap k R)
  change WittVector.frobenius (f (e.symm b)) = f b
  have h (z : W k) : WittVector.frobenius (f z) = f (WittVector.frobenius z) := by
    apply WittVector.ext
    intro i
    simp only [f, WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]
  exact (h (e.symm b)).trans (congrArg f (e.apply_symm_apply b))

/-- Scalar multiplication on a window uses its inverse Frobenius twist. -/
def smulWindow (a : W k) (x : ℕ → R) (n i : ℕ) : R :=
  (window p n x * scalarLift k n a).coeff (n - i)

/-- Scalar multiplication stabilizes in the nilpotent tail. The scalar
twist is compatible with padding by the Witt projection formula. -/
theorem smulWindow_succ {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : N + m ≤ n + 1) (hi : i + m ≤ n + 1) (hin : i ≤ n)
    (a : W k) {x : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) :
    smulWindow k a x (n + 1) i = smulWindow k a x n i := by
  let j := n + 1 - i
  have hj : m ≤ j := by dsimp [j]; omega
  let b := scalarLift (R := R) k (n + 1) a
  have hv := peval_window_step (p := p) (j := j) (fun v : Fin 2 => v = 0) I hI hn hj
    (WittVector.wittMul p j) (wittMul_weighted_factor 0 j) (fun _ => x) (fun _ _ => hx) (fun _ => b)
  have hu (z : W R) :
      chooseWindow (fun v : Fin 2 => v = 0) (fun _ => z) (fun _ => b) = ![z.coeff, b.coeff] := by
    funext v
    fin_cases v <;> rfl
  rw [hu, hu, ← WittVector.mul_coeff, ← WittVector.mul_coeff] at hv
  have he : j = n - i + 1 := by dsimp [j]; omega
  change (window p (n + 1) x * b).coeff j = _
  rw [hv, ← WittVector.verschiebung_mul_frobenius, he, WittVector.verschiebung_coeff_add_one]
  rw [show WittVector.frobenius b = scalarLift k n a from scalarLift_succ (R := R) k n a]
  rfl

theorem smulWindow_stable {I : Ideal R} {N m n i : ℕ} (hI : I ^ (m + 1) = ⊥)
    (hn : max N i + m ≤ n) (a : W k) {x : ℕ → R} (hx : ∀ j ≥ N, x j ∈ I) :
    smulWindow k a x n i = smulWindow k a x (max N i + m) i :=
  window_stable (z := fun r => smulWindow k a x r i) hn
    fun _ hN hi hir => smulWindow_succ k hI hN hi hir a hx

end Scalar

end Langlands.WittCovector
