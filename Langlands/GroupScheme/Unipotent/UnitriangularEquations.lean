import Langlands.GroupScheme.Unipotent.NilpotentExpLog
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Unitriangular matrix groups cut out by polynomial equations

A family of unitriangular matrix groups `R ↦ S(R)`, indexed by commutative algebras `R` over a
field `F` of characteristic zero, defined by an ideal of polynomials in the matrix entries and
closed under products. Its Lie algebra `𝔲 ⊆ Mat_n(F)` is the space of tangent vectors at `1`.
The truncated exponential maps `𝔲` into `S(F)` and the truncated logarithm maps `S(F)`
into `𝔲`.
-/

noncomputable section

namespace Langlands.GroupScheme.Unipotent

open Finset
open scoped Nat

universe u

section Calculus

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ]

/-- The chain rule for a derivation along the evaluation of a multivariate polynomial. -/
theorem derivation_mvAeval {R M : Type*} [CommRing R] [Algebra F R] [AddCommGroup M]
    [Module R M] [Module F M] [IsScalarTower F R M] (d : Derivation F R M) (a : σ → R)
    (f : MvPolynomial σ F) :
    d (MvPolynomial.aeval a f) =
      ∑ i, MvPolynomial.aeval a (MvPolynomial.pderiv i f) • d (a i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_sum]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.aeval_X, add_smul, sum_add_distrib, mul_smul]
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => smul_comm _ _ _
    · rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

omit [Fintype σ] in
/-- First-order Taylor expansion of a polynomial at a dual-number point: first component. -/
theorem fst_mvAeval_dual {R : Type*} [CommRing R] [Algebra F R] (a b : σ → R)
    (f : MvPolynomial σ F) :
    (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (b i) :
      DualNumber R)) f).fst = MvPolynomial.aeval a f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.fst_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, TrivSqZeroExt.fst_mul, hp, MvPolynomial.aeval_X, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

/-- First-order Taylor expansion of a polynomial at a dual-number point: the coefficient of
`ε` is the derivative in the direction `b`. -/
theorem snd_mvAeval_dual {R : Type*} [CommRing R] [Algebra F R] (a b : σ → R)
    (f : MvPolynomial σ F) :
    (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (b i) :
      DualNumber R)) f).snd =
      ∑ i, MvPolynomial.aeval a (MvPolynomial.pderiv i f) * b i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, DualNumber.snd_mul, fst_mvAeval_dual, hp, MvPolynomial.aeval_X]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X,
      add_mul, sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

end Calculus

section Filtration

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Matrices supported strictly above the `k - 1`-st superdiagonal: `Y i j = 0` if `j < i + k`. -/
def nfilt (R : Type*) [CommRing R] (n k : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {Y | ∀ i j : Fin n, (j : ℕ) < i + k → Y i j = 0}
  add_mem' hY hZ i j h := by simp [hY i j h, hZ i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' c Y hY i j h := by simp [hY i j h]

theorem mem_nfilt {k : ℕ} {Y : Matrix (Fin n) (Fin n) R} :
    Y ∈ nfilt R n k ↔ ∀ i j : Fin n, (j : ℕ) < i + k → Y i j = 0 := Iff.rfl

theorem mul_mem_nfilt {a b : ℕ} {Y Z : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n a)
    (hZ : Z ∈ nfilt R n b) : Y * Z ∈ nfilt R n (a + b) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < i + a
  · rw [hY i l hl, zero_mul]
  · rw [hZ l j (by omega), mul_zero]

theorem nfilt_anti {a b : ℕ} (h : a ≤ b) : nfilt R n b ≤ nfilt R n a :=
  fun _ hY i j hij => hY i j (by omega)

theorem pow_mem_nfilt {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n 1) (k : ℕ) :
    Y ^ k ∈ nfilt R n k := by
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne (by rintro rfl; omega)]
  | succ k ih => rw [pow_succ]; exact mul_mem_nfilt ih hY

theorem eq_zero_of_mem_nfilt {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n n) : Y = 0 := by
  ext i j
  exact hY i j (by omega)

theorem pow_eq_zero_of_mem_nfilt {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n 1) :
    Y ^ n = 0 :=
  eq_zero_of_mem_nfilt (pow_mem_nfilt hY n)

theorem mul_mem_nfilt_of_left {k : ℕ} {Y Z : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n 1)
    (hZ : Z ∈ nfilt R n k) : Y * Z ∈ nfilt R n (k + 1) := by
  rw [add_comm]; exact mul_mem_nfilt hY hZ

theorem mul_mem_nfilt_of_right {k : ℕ} {Y Z : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n k)
    (hZ : Z ∈ nfilt R n 1) : Y * Z ∈ nfilt R n (k + 1) :=
  mul_mem_nfilt hY hZ

variable {F : Type*} [Field F] [Algebra F R]

theorem smul_mem_nfilt {k : ℕ} (c : F) {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n k) :
    c • Y ∈ nfilt R n k := by
  intro i j h; simp [hY i j h]

/-- The truncated exponential of a matrix in `nfilt R n 1` is unitriangular. -/
theorem uexp_sub_one_mem_nfilt {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n 1) :
    uexp F n Y - 1 ∈ nfilt R n 1 := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ m =>
    rw [uexp_succ, add_sub_cancel_left]
    exact mul_mem_nfilt hY (Submodule.sum_mem _ fun i _ =>
      smul_mem_nfilt (F := F) _ (nfilt_anti (Nat.zero_le i) (pow_mem_nfilt hY i)))

/-- The truncated logarithm of a unitriangular matrix lies in `nfilt R n 1`. -/
theorem ulog_mem_nfilt {g : Matrix (Fin n) (Fin n) R} (hg : g - 1 ∈ nfilt R n 1) :
    ulog F n g ∈ nfilt R n 1 := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ m =>
    rw [ulog_succ]
    exact mul_mem_nfilt hg (Submodule.sum_mem _ fun i _ =>
      smul_mem_nfilt (F := F) _ (nfilt_anti (Nat.zero_le i) (pow_mem_nfilt hg i)))

end Filtration

section Equations

variable (F : Type u) [Field F] (n : ℕ)

/-- Evaluation of a polynomial in the matrix entries at a matrix `g`. -/
def matEval {R : Type*} [CommRing R] [Algebra F R] (g : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (Fin n × Fin n) F →ₐ[F] R :=
  MvPolynomial.aeval fun p => g p.1 p.2

/-- Polynomial equations in the entries of `n × n` matrices over `F` whose solutions over every
commutative `F`-algebra are unitriangular and form a monoid. -/
structure UnitriangularEquations where
  /-- The defining ideal. -/
  ideal : Ideal (MvPolynomial (Fin n × Fin n) F)
  diag_mem : ∀ i, (MvPolynomial.X (i, i) - 1 : MvPolynomial (Fin n × Fin n) F) ∈ ideal
  lower_mem : ∀ i j : Fin n, j < i →
    (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F) ∈ ideal
  one_mem' : ∀ f ∈ ideal, matEval F n (1 : Matrix (Fin n) (Fin n) F) f = 0
  mul_mem' : ∀ (R : Type u) [CommRing R] [Algebra F R] (g h : Matrix (Fin n) (Fin n) R),
    (∀ f ∈ ideal, matEval F n g f = 0) → (∀ f ∈ ideal, matEval F n h f = 0) →
      ∀ f ∈ ideal, matEval F n (g * h) f = 0

variable {F n}

theorem matEval_map {R R' : Type*} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (φ : R →ₐ[F] R') (g : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (Fin n × Fin n) F) :
    matEval F n (g.map φ) f = φ (matEval F n g f) := by
  rw [matEval, matEval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

namespace UnitriangularEquations

variable (G : UnitriangularEquations F n)

/-- The solutions over `R`. -/
def points (R : Type*) [CommRing R] [Algebra F R] : Set (Matrix (Fin n) (Fin n) R) :=
  {g | ∀ f ∈ G.ideal, matEval F n g f = 0}

variable {G}

theorem map_mem_points {R R' : Type*} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (φ : R →ₐ[F] R') {g : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) :
    g.map φ ∈ G.points R' := fun f hf => by rw [matEval_map, hg f hf, map_zero]

theorem one_mem_points (R : Type*) [CommRing R] [Algebra F R] :
    (1 : Matrix (Fin n) (Fin n) R) ∈ G.points R := by
  have h : (1 : Matrix (Fin n) (Fin n) R) = (1 : Matrix (Fin n) (Fin n) F).map
      (Algebra.ofId F R) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rw [h]
  exact map_mem_points _ G.one_mem'

theorem mul_mem_points {R : Type u} [CommRing R] [Algebra F R]
    {g h : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) (hh : h ∈ G.points R) :
    g * h ∈ G.points R :=
  G.mul_mem' R g h hg hh

theorem pow_mem_points {R : Type u} [CommRing R] [Algebra F R]
    {g : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) (k : ℕ) : g ^ k ∈ G.points R := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_points R
  | succ k ih => rw [pow_succ]; exact mul_mem_points ih hg

theorem sub_one_mem_nfilt {R : Type*} [CommRing R] [Algebra F R]
    {g : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) : g - 1 ∈ nfilt R n 1 := by
  intro i j h
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  · have := hg _ (G.lower_mem i j h)
    simp only [matEval, MvPolynomial.aeval_X] at this
    rw [Matrix.sub_apply, this, Matrix.one_apply_ne (by intro e; subst e; exact lt_irrefl _ h),
      sub_zero]
  · have hij : j = i := Fin.ext h
    subst hij
    have := hg _ (G.diag_mem j)
    simp only [matEval, map_sub, MvPolynomial.aeval_X, map_one] at this
    rw [Matrix.sub_apply, Matrix.one_apply_eq, this]

/-- The tangent space at `1`: the matrices `Y` with `∑ ∂f/∂x_p (1) Y_p = 0` for every
defining equation `f`. -/
def lie : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {Y | ∀ f ∈ G.ideal,
    ∑ p, matEval F n 1 (MvPolynomial.pderiv p f) * Y p.1 p.2 = 0}
  add_mem' hY hZ f hf := by
    simp only [Matrix.add_apply, mul_add, sum_add_distrib, hY f hf, hZ f hf, add_zero]
  zero_mem' f _ := by simp
  smul_mem' c Y hY f hf := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hY f hf, mul_zero]

/-- The dual-number matrix `g + ε Z`. -/
def dualMat {R : Type*} [CommRing R] (g Z : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (DualNumber R) :=
  fun i j => TrivSqZeroExt.inl (g i j) + TrivSqZeroExt.inr (Z i j)

theorem fst_matEval_dualMat {R : Type*} [CommRing R] [Algebra F R]
    (g Z : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (Fin n × Fin n) F) :
    (matEval F n (dualMat g Z) f).fst = matEval F n g f := by
  unfold matEval dualMat
  exact fst_mvAeval_dual _ _ f

theorem snd_matEval_dualMat {R : Type*} [CommRing R] [Algebra F R]
    (g Z : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (Fin n × Fin n) F) :
    (matEval F n (dualMat g Z) f).snd =
      ∑ p, matEval F n g (MvPolynomial.pderiv p f) * Z p.1 p.2 := by
  unfold matEval dualMat
  exact snd_mvAeval_dual _ _ f

/-- `Y ∈ 𝔲` if and only if `1 + ε Y` is a solution over the dual numbers. -/
theorem mem_lie_iff {Y : Matrix (Fin n) (Fin n) F} :
    Y ∈ G.lie ↔ dualMat 1 Y ∈ G.points (DualNumber F) := by
  constructor
  · intro hY f hf
    ext
    · rw [fst_matEval_dualMat]; exact G.one_mem' f hf
    · rw [snd_matEval_dualMat]; exact hY f hf
  · intro h f hf
    have := congrArg TrivSqZeroExt.snd (h f hf)
    rwa [snd_matEval_dualMat] at this

theorem lie_mem_nfilt {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) : Y ∈ nfilt F n 1 := by
  classical
  intro i j h
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  · have := hY _ (G.lower_mem i j h)
    simp only [MvPolynomial.pderiv_X, Pi.single_apply] at this
    rw [sum_eq_single (i, j)] at this
    · simpa [matEval] using this
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  · have hij : j = i := Fin.ext h
    subst hij
    have := hY _ (G.diag_mem j)
    simp only [map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_one, sub_zero,
      Pi.single_apply] at this
    rw [sum_eq_single (j, j)] at this
    · simpa [matEval] using this
    · intro p _ hp; simp [Ne.symm hp]
    · simp

end UnitriangularEquations

end Equations

section ExpPath

variable {F : Type u} [Field F] {n : ℕ}

open Polynomial in
/-- The one-parameter family `t ↦ exp (t Y)`, as a matrix with polynomial entries. -/
def expPath (Y : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F[X] :=
  uexp F n ((X : F[X]) • Y.map C)

open Polynomial in
theorem coeff_expPath (Y : Matrix (Fin n) (Fin n) F) (i j : Fin n) (m : ℕ) :
    (expPath Y i j).coeff m = if m < n then (m ! : F)⁻¹ * (Y ^ m) i j else 0 := by
  have h : ∀ k : ℕ, ((X : F[X]) • Y.map C) ^ k = (X ^ k : F[X]) • (Y ^ k).map C := by
    intro k
    rw [smul_pow]
    congr 1
    exact (map_pow (C : F →+* F[X]).mapMatrix Y k).symm
  have hk : ∀ k : ℕ, (((k ! : F)⁻¹ • ((X : F[X]) • Y.map C) ^ k) i j).coeff m =
      if m = k then (k ! : F)⁻¹ * (Y ^ k) i j else 0 := by
    intro k
    rw [h, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, coeff_smul, smul_eq_mul,
      smul_eq_mul, X_pow_mul, coeff_C_mul_X_pow, mul_ite, mul_zero]
  rw [expPath, uexp, Matrix.sum_apply, finsetSum_coeff]
  simp only [hk, sum_ite_eq, mem_range]

open Polynomial in
/-- At `t = 0` the path `exp (t Y)` is the identity matrix. -/
theorem eval_zero_expPath (Y : Matrix (Fin n) (Fin n) F) :
    (expPath Y).map (eval 0) = 1 := by
  ext i j
  have hn : 0 < n := Fin.pos i
  rw [Matrix.map_apply, ← coeff_zero_eq_eval_zero, coeff_expPath]
  simp only [hn, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]

open Polynomial in
/-- Evaluating the path `exp (t Y)` at `t = c` gives `exp (c Y)`. -/
theorem eval_expPath (Y : Matrix (Fin n) (Fin n) F) (c : F) :
    (expPath Y).map (eval c) = uexp F n (c • Y) := by
  have h := map_uexp (F := F) (Polynomial.aeval c).mapMatrix n ((X : F[X]) • Y.map C)
  rw [AlgHom.mapMatrix_apply] at h
  rw [expPath]
  refine h.trans (congrArg _ ?_)
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

open Polynomial in
/-- The path `exp (t Y)` solves `c' = c Y` when `Y ^ n = 0`. -/
theorem derivative_expPath [CharZero F] {Y : Matrix (Fin n) (Fin n) F} (hY : Y ^ n = 0)
    (i j : Fin n) : derivative (expPath Y i j) = (expPath Y * Y.map C) i j := by
  ext m
  rw [coeff_derivative, coeff_expPath, Matrix.mul_apply, finsetSum_coeff]
  simp only [Matrix.map_apply, coeff_mul_C, coeff_expPath]
  have hR : ∑ l, (if m < n then (m ! : F)⁻¹ * (Y ^ m) i l else 0) * Y l j =
      if m < n then (m ! : F)⁻¹ * (Y ^ (m + 1)) i j else 0 := by
    split_ifs
    · simp only [mul_assoc, ← mul_sum, pow_succ, Matrix.mul_apply]
    · simp
  rw [hR]
  by_cases hm : m + 1 < n
  · have hm' : m < n := by omega
    simp only [hm, hm', ↓reduceIte]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    push_cast at this ⊢
    field_simp
  · simp only [hm, ↓reduceIte]
    split_ifs with h
    · have : m + 1 = n := by omega
      rw [this, hY]
      simp
    · simp

open Polynomial in
/-- The derivative of `exp (t Y)` at `t = 0` is `Y`. -/
theorem eval_derivative_expPath_zero {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ nfilt F n 1) (i j : Fin n) : (derivative (expPath Y i j)).eval 0 = Y i j := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_expPath]
  split_ifs with h
  · simp
  · have := i.isLt
    have := j.isLt
    rw [hY i j (by omega)]
    simp

end ExpPath

section Closure

variable {F : Type u} [Field F] {n : ℕ}

open Polynomial in
/-- Evaluating a polynomial matrix at `t` commutes with polynomial equations in the entries. -/
theorem eval_matEval (c : Matrix (Fin n) (Fin n) F[X]) (t : F)
    (f : MvPolynomial (Fin n × Fin n) F) :
    (matEval F n c f).eval t = matEval F n (c.map (eval t)) f :=
  (matEval_map (Polynomial.aeval t) c f).symm

open Polynomial in
/-- The chain rule for a polynomial in the entries of a polynomial matrix. -/
theorem derivative_matEval (c : Matrix (Fin n) (Fin n) F[X])
    (f : MvPolynomial (Fin n × Fin n) F) :
    derivative (matEval F n c f) =
      ∑ p, matEval F n c (MvPolynomial.pderiv p f) * derivative (c p.1 p.2) := by
  have h := derivation_mvAeval (Polynomial.derivative' (R := F))
    (fun p : Fin n × Fin n => c p.1 p.2) f
  simp only [Polynomial.derivative'_apply, smul_eq_mul] at h
  unfold matEval
  exact h

/-- The entries of `x * Y` as polynomials in the entries of `x`. -/
def rightMul (Y : Matrix (Fin n) (Fin n) F) (p : Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n) F :=
  ∑ l, MvPolynomial.X (p.1, l) * MvPolynomial.C (Y l p.2)

theorem matEval_rightMul {R : Type*} [CommRing R] [Algebra F R]
    (g : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin n) (Fin n) F) (p : Fin n × Fin n) :
    matEval F n g (rightMul Y p) = (g * Y.map (algebraMap F R)) p.1 p.2 := by
  simp [rightMul, matEval, Matrix.mul_apply, MvPolynomial.aeval_X]

/-- The derivative of a polynomial along the left-invariant vector field `x ↦ x Y`. -/
def invDeriv (Y : Matrix (Fin n) (Fin n) F) (f : MvPolynomial (Fin n × Fin n) F) :
    MvPolynomial (Fin n × Fin n) F :=
  ∑ p, MvPolynomial.pderiv p f * rightMul Y p

theorem matEval_invDeriv {R : Type*} [CommRing R] [Algebra F R]
    (g : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin n) (Fin n) F)
    (f : MvPolynomial (Fin n × Fin n) F) :
    matEval F n g (invDeriv Y f) =
      ∑ p, matEval F n g (MvPolynomial.pderiv p f) * (g * Y.map (algebraMap F R)) p.1 p.2 := by
  simp only [invDeriv, map_sum, map_mul, matEval_rightMul]

theorem matEval_one {R : Type*} [CommRing R] [Algebra F R]
    (f : MvPolynomial (Fin n × Fin n) F) :
    matEval F n (1 : Matrix (Fin n) (Fin n) R) f = algebraMap F R (matEval F n 1 f) := by
  have h : (1 : Matrix (Fin n) (Fin n) R) =
      (1 : Matrix (Fin n) (Fin n) F).map (Algebra.ofId F R) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rw [h, matEval_map]
  rfl

namespace UnitriangularEquations

variable {G : UnitriangularEquations F n}

/-- A tangent vector `Y` at `1` gives the dual-number solution `1 + ε Y` over every algebra. -/
theorem dualMat_one_mem_points {R : Type*} [CommRing R] [Algebra F R]
    {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) :
    dualMat (1 : Matrix (Fin n) (Fin n) R) (Y.map (algebraMap F R)) ∈
      G.points (DualNumber R) := by
  intro f hf
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_matEval_dualMat, matEval_one, G.one_mem' f hf, map_zero, TrivSqZeroExt.fst_zero]
  · rw [snd_matEval_dualMat, TrivSqZeroExt.snd_zero]
    have h : ∀ p : Fin n × Fin n, matEval F n (1 : Matrix (Fin n) (Fin n) R)
        (MvPolynomial.pderiv p f) * Y.map (algebraMap F R) p.1 p.2 =
          algebraMap F R (matEval F n 1 (MvPolynomial.pderiv p f) * Y p.1 p.2) := fun p => by
      rw [matEval_one, Matrix.map_apply, map_mul]
    rw [sum_congr rfl fun p _ => h p, ← map_sum, hY f hf, map_zero]

/-- If `g` is a solution and `Y` a tangent vector at `1`, then `g + ε g Y` is a solution over
the dual numbers. -/
theorem dualMat_mul_mem_points {R : Type u} [CommRing R] [Algebra F R]
    {g : Matrix (Fin n) (Fin n) R} (hg : g ∈ G.points R) {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ G.lie) :
    dualMat g (g * Y.map (algebraMap F R)) ∈ G.points (DualNumber R) := by
  classical
  have h : dualMat g (g * Y.map (algebraMap F R)) =
      g.map (TrivSqZeroExt.inlAlgHom F R R) * dualMat 1 (Y.map (algebraMap F R)) := by
    refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
    · simp [dualMat, Matrix.mul_apply, TrivSqZeroExt.fst_sum, Matrix.one_apply]
    · simp [dualMat, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
      exact sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]
  rw [h]
  exact mul_mem_points (map_mem_points _ hg) (dualMat_one_mem_points hY)

/-- The defining ideal is stable under the left-invariant derivation attached to a tangent
vector at `1`. -/
theorem invDeriv_mem {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie)
    {f : MvPolynomial (Fin n × Fin n) F} (hf : f ∈ G.ideal) : invDeriv Y f ∈ G.ideal := by
  let u : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F ⧸ G.ideal) :=
    fun i j => Ideal.Quotient.mk G.ideal (MvPolynomial.X (i, j))
  have hu : ∀ h, matEval F n u h = Ideal.Quotient.mk G.ideal h := by
    intro h
    have : matEval F n u = Ideal.Quotient.mkₐ F G.ideal :=
      MvPolynomial.algHom_ext fun p => by simp [matEval, u]
    rw [this]
    rfl
  have hpt : u ∈ G.points _ := fun h hh => by
    rw [hu]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hh
  have := congrArg TrivSqZeroExt.snd (dualMat_mul_mem_points hpt hY f hf)
  rw [snd_matEval_dualMat, TrivSqZeroExt.snd_zero] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hu, matEval_invDeriv]
  exact this

open Polynomial in
/-- Every defining equation vanishes on the path `exp (t Y)` for a tangent vector `Y`. -/
theorem matEval_expPath_eq_zero [CharZero F] {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie)
    {f : MvPolynomial (Fin n × Fin n) F} (hf : f ∈ G.ideal) :
    matEval F n (expPath Y) f = 0 := by
  have hYn : Y ^ n = 0 := pow_eq_zero_of_mem_nfilt (lie_mem_nfilt hY)
  have key : ∀ h, derivative (matEval F n (expPath Y) h) =
      matEval F n (expPath Y) (invDeriv Y h) := by
    intro h
    rw [derivative_matEval, matEval_invDeriv]
    refine sum_congr rfl fun p _ => ?_
    rw [derivative_expPath hYn, Polynomial.algebraMap_eq]
  have iter : ∀ k h, derivative^[k] (matEval F n (expPath Y) h) =
      matEval F n (expPath Y) ((invDeriv Y)^[k] h) := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply', ih, key, Function.iterate_succ_apply']
  have mem : ∀ k, (invDeriv Y)^[k] f ∈ G.ideal := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact invDeriv_mem hY ih
  ext k
  have h1 : (derivative^[k] (matEval F n (expPath Y) f)).coeff 0 = 0 := by
    rw [iter, coeff_zero_eq_eval_zero, eval_matEval, eval_zero_expPath]
    exact G.one_mem' _ (mem k)
  rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul] at h1
  rw [coeff_zero]
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))

/-- The truncated exponential maps the tangent space at `1` into the solutions over `F`. -/
theorem uexp_mem_points [CharZero F] {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ G.lie) :
    uexp F n Y ∈ G.points F := by
  intro f hf
  have h := eval_expPath Y 1
  rw [one_smul] at h
  rw [← h, ← eval_matEval, matEval_expPath_eq_zero hY hf, Polynomial.eval_zero]

open Polynomial in
/-- The truncated logarithm maps the solutions over `F` into the tangent space at `1`. -/
theorem ulog_mem_lie [CharZero F] {g : Matrix (Fin n) (Fin n) F} (hg : g ∈ G.points F) :
    ulog F n g ∈ G.lie := by
  have hg1 := sub_one_mem_nfilt hg
  have hLn : ulog F n g ∈ nfilt F n 1 := ulog_mem_nfilt hg1
  set L := ulog F n g with hL
  have hLpow : L ^ n = 0 := pow_eq_zero_of_mem_nfilt hLn
  have hexp : uexp F n L = g := uexp_ulog (pow_eq_zero_of_mem_nfilt hg1)
  have hsm : ∀ t : F, (t • L) ^ n = 0 := fun t => by rw [smul_pow, hLpow, smul_zero]
  have hk : ∀ k : ℕ, uexp F n ((k : F) • L) = g ^ k := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, ← eval_expPath, eval_zero_expPath, pow_zero]
    | succ k ih =>
      have h2 := hsm ((k : F) + 1)
      rw [add_smul, one_smul] at h2
      rw [Nat.cast_succ, add_smul, one_smul,
        uexp_add_of_commute ((Commute.refl L).smul_left _) (hsm _) hLpow h2, ih, hexp, pow_succ]
  have hq : ∀ f ∈ G.ideal, matEval F n (expPath L) f = 0 := by
    intro f hf
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := F)))
    rintro _ ⟨k, rfl⟩
    change eval (k : F) (matEval F n (expPath L) f) = 0
    rw [eval_matEval, eval_expPath, hk]
    exact pow_mem_points hg k f hf
  intro f hf
  have h0 := congrArg (fun q => (derivative q).eval 0) (hq f hf)
  simp only [derivative_zero, eval_zero] at h0
  rw [derivative_matEval, eval_finsetSum] at h0
  rw [← h0]
  refine sum_congr rfl fun p _ => ?_
  rw [eval_mul, eval_matEval, eval_zero_expPath, eval_derivative_expPath_zero hLn]

end UnitriangularEquations

end Closure

end Langlands.GroupScheme.Unipotent
