import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Separable
import Langlands.GroupScheme.Rational.UnipotentPowerPolynomial

/-! # Exponential polynomials in one integer variable -/

noncomputable section

universe u

open Polynomial

set_option autoImplicit false

namespace Langlands.GroupScheme.JordanComponents

variable (K : Type u) [Field K]

/-- The algebra of exponential polynomials: finite sums `∑ w, [w] p_w(X)` with `w` a unit of
`K` and `p_w` a polynomial. -/
abbrev ExpPolyAlgebra : Type u := MonoidAlgebra K[X] Kˣ

/-- Evaluation of an exponential polynomial with exponent `a` and parameter `b`: the basis
element `[w] p` goes to `p(b) * w ^ a`. -/
def expEval (a : ℕ) (b : K) : ExpPolyAlgebra K →ₐ[K] K :=
  MonoidAlgebra.liftNCAlgHom (Polynomial.aeval b) ((powMonoidHom a).comp (Units.coeHom K))
    (fun _ _ => Commute.all _ _)

variable {K}

@[simp] theorem expEval_single (a : ℕ) (b : K) (w : Kˣ) (p : K[X]) :
    expEval K a b (MonoidAlgebra.single w p) = p.eval b * (w : K) ^ a := by
  simp [expEval, MonoidAlgebra.coe_liftNCAlgHom]

theorem expEval_apply (a : ℕ) (b : K) (φ : ExpPolyAlgebra K) :
    expEval K a b φ = φ.coeff.sum (fun w p => p.eval b * (w : K) ^ a) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single φ]
  rw [map_finsuppSum]
  simp only [expEval_single]

/-- The sequence `k ↦ f k * w ^ k`. -/
def twistSeq (w : K) (f : K → K) : ℕ → K := fun k => f k * w ^ k

variable (K) in
/-- The shift operator on sequences. -/
def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ

theorem shift_sub_twistSeq (w : K) (f : K → K) :
    (shift K - w • 1) (twistSeq w f) = w • twistSeq w (fwdDiff 1 f) := by
  funext k
  simp only [shift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.funLeft_apply, twistSeq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fwdDiff,
    Nat.cast_succ, pow_succ]
  ring

theorem shift_sub_pow_twistSeq (w : K) (n : ℕ) (f : K → K) :
    ((shift K - w • 1) ^ n) (twistSeq w f) = w ^ n • twistSeq w ((fwdDiff 1)^[n] f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, shift_sub_twistSeq, map_smul, ih, smul_smul,
      ← pow_succ', Function.iterate_succ_apply]

theorem twistSeq_mem_maxGenEigenspace (w : K) (p : K[X]) :
    twistSeq w (fun x => p.eval x) ∈ (shift K).maxGenEigenspace w := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨p.natDegree + 1, ?_⟩
  rw [shift_sub_pow_twistSeq, Polynomial.fwdDiff_iter_degree_add_one_eq_zero]
  funext k
  simp [twistSeq]

/-- **Independence of exponential polynomials.** In characteristic zero, an exponential
polynomial whose diagonal values `k ↦ ∑ w, p_w(k) w ^ k` vanish at every natural number
`k` is zero. -/
theorem eq_zero_of_expEval_diag [CharZero K] (φ : ExpPolyAlgebra K)
    (h : ∀ k : ℕ, expEval K k (k : K) φ = 0) : φ = 0 := by
  classical
  have hind : iSupIndep ((shift K).maxGenEigenspace ∘ (Units.val : Kˣ → K)) :=
    (Module.End.independent_maxGenEigenspace (shift K)).comp Units.val_injective
  have hsum : ∑ w ∈ φ.coeff.support, twistSeq (w : K) (fun x => (φ.coeff w).eval x) = 0 := by
    funext k
    have hk := h k
    rw [expEval_apply, Finsupp.sum] at hk
    simpa only [Finset.sum_apply, Pi.zero_apply, twistSeq] using hk
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind φ.coeff.support
    (fun w => twistSeq (w : K) (fun x => (φ.coeff w).eval x))
    (fun w _ => twistSeq_mem_maxGenEigenspace (w : K) (φ.coeff w)) hsum
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun w => ?_
  by_cases hw : w ∈ φ.coeff.support
  · have h0 := hzero w hw
    rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    apply UnipotentMatrix.polynomial_eq_zero_of_eval_natCast K
    intro n
    have hn := congrFun h0 n
    simp only [twistSeq, Pi.zero_apply, mul_eq_zero] at hn
    rcases hn with hn | hn
    · exact hn
    · exact absurd (pow_eq_zero_iff'.mp hn).1 w.ne_zero
  · simpa using hw

/-- Pairing the values `a ↦ expEval K a 0 φ` with the coefficients of a polynomial `q`
evaluates `q` at the exponents of `φ`. -/
theorem sum_coeff_mul_expEval (q : K[X]) (φ : ExpPolyAlgebra K) :
    ∑ a ∈ Finset.range (q.natDegree + 1), q.coeff a * expEval K a 0 φ =
      φ.coeff.sum (fun w p => p.eval 0 * q.eval (w : K)) := by
  simp only [expEval_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [eval_eq_sum_range (x := (w : K)) (p := q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- If the powers `T ^ a` of a square matrix are the values at `(a, 0)` of one matrix of
exponential polynomials, then `T` is semisimple: it is annihilated by the squarefree
polynomial `∏ w (X - w)` over the exponents `w` occurring in the entries. -/
theorem isSemisimple_of_expEval_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Matrix ι ι (ExpPolyAlgebra K)) (T : Matrix ι ι K)
    (h : ∀ a : ℕ, (expEval K a 0).mapMatrix Ω = T ^ a) :
    Module.End.IsSemisimple (Matrix.toLin' T) := by
  classical
  let W : Finset Kˣ :=
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (Ω i j).coeff.support
  let q : K[X] := ∏ w ∈ W, (X - C (w : K))
  have hq : Squarefree q :=
    (separable_prod_X_sub_C_iff'.2 fun x _ y _ hxy => Units.val_injective hxy).squarefree
  have hT : aeval T q = 0 := by
    ext i j
    rw [aeval_eq_sum_range, Matrix.sum_apply, Matrix.zero_apply]
    simp only [← h, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    rw [sum_coeff_mul_expEval, Finsupp.sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwW : w ∈ W := Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hw⟩⟩
    rw [eval_prod, Finset.prod_eq_zero hwW (by simp), mul_zero]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hq
  rw [show Matrix.toLin' T = Matrix.toLinAlgEquiv' T from rfl, aeval_algHom_apply, hT,
    map_zero]

end Langlands.GroupScheme.JordanComponents
