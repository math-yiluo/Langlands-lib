import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonStrictIntegral
import Langlands.Representation.Archimedean.RealCartanCompactSupport

/-! # Sign-weighted sums and the compact picture of the real principal series -/

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open PrincipalSeriesExtension GramFormula RealGramFunction

set_option backward.isDefEq.respectTransparency false

namespace RealCompactPicture

variable {n : ℕ}

/-! ## Signs indexed by Booleans -/

/-- The sign `-1` for `true` and `1` for `false`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

theorem boolSign_xor (b t : Bool) : boolSign (xor b t) = boolSign b * boolSign t := by
  cases b <;> cases t <;> simp [boolSign]

theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

theorem signReal_boolSign (b : Bool) : signReal (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign, signReal]

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [boolSign] at h

/-! ## Sign substitution and sign-weighted sums of polynomials -/

/-- The polynomial `P(ε_i X_{ij})`, substituting `ε_i X_{ij}` for each variable `X_{ij}`. -/
def signSubst (ε : Fin n → ℝ) (P : MvPolynomial (Fin n × Fin n) ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  MvPolynomial.aeval
    (fun ij : Fin n × Fin n => MvPolynomial.C ((ε ij.1 : ℝ) : ℂ) * MvPolynomial.X ij) P

theorem eval_signSubst (ε : Fin n → ℝ) (P : MvPolynomial (Fin n × Fin n) ℂ)
    (Y : Fin n × Fin n → ℂ) :
    MvPolynomial.eval Y (signSubst ε P) =
      MvPolynomial.eval (fun ij => ((ε ij.1 : ℝ) : ℂ) * Y ij) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [signSubst]
  | add p q hp hq => simp only [signSubst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [signSubst, map_mul] at hp ⊢; rw [hp]; simp

/-- The value `∏_l ε_l^{p_l}` of the sign character with exponents `p` at the signs of `b`. -/
def signCharacter (p : Fin n → ℕ) (b : Fin n → Bool) : ℂ :=
  ∏ l, ((boolSign (b l) : ℝ) : ℂ) ^ p l

theorem signCharacter_mul_self (p : Fin n → ℕ) (b : Fin n → Bool) :
    signCharacter p b * signCharacter p b = 1 := by
  simp only [signCharacter, ← Finset.prod_mul_distrib, ← mul_pow, ← Complex.ofReal_mul,
    boolSign_mul_self, Complex.ofReal_one, one_pow, Finset.prod_const_one]

/-- The sign-weighted sum `∑_b χ_p(ε_b) P(ε_b X)`. Dividing by `2 ^ n` gives the
projection onto polynomials with the sign character of exponents `p`. -/
def signProjection (p : Fin n → ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ b : Fin n → Bool, MvPolynomial.C (signCharacter p b) * signSubst (fun i => boolSign (b i)) P

theorem eval_signProjection (p : Fin n → ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ)
    (Y : Fin n × Fin n → ℂ) :
    MvPolynomial.eval Y (signProjection p P) =
      ∑ b : Fin n → Bool, signCharacter p b *
        MvPolynomial.eval (fun ij => ((boolSign (b ij.1) : ℝ) : ℂ) * Y ij) P := by
  simp only [signProjection, map_sum, map_mul, MvPolynomial.eval_C, eval_signSubst]

/-- The weighted sum has the sign parity of every character whose values at the signs are
`sgn(x)^{p_l}`. -/
theorem hasSignParity_signProjection {χ : ℕ → ℝˣ → ℂ} (p : Fin n → ℕ)
    (hpar : ∀ (l : Fin n) (x : ℝˣ), χ l (signUnit x) = ((signReal x : ℝ) : ℂ) ^ p l)
    (P : MvPolynomial (Fin n × Fin n) ℂ) : HasSignParity χ (signProjection p P) := by
  intro a Y
  let t : Fin n → Bool := fun i => !decide (0 < (a i : ℝ))
  have ht (i : Fin n) : signReal (a i) = boolSign (t i) := by
    simp only [t, signReal, boolSign]
    by_cases h : 0 < (a i : ℝ) <;> simp [h]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b i => xor (b i) (t i)
      invFun := fun b i => xor (b i) (t i)
      left_inv := fun b => by funext i; simp
      right_inv := fun b => by funext i; simp }
  have hchar (b : Fin n → Bool) : signCharacter p (e b) = signCharacter p b * signCharacter p t := by
    simp only [signCharacter, ← Finset.prod_mul_distrib, ← mul_pow, ← Complex.ofReal_mul]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [e, boolSign_xor]
  have hprod : ∏ l : Fin n, χ l (signUnit (a l)) = signCharacter p t := by
    simp only [signCharacter]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hpar, ht]
  let R : (Fin n → Bool) → ℂ := fun b => signCharacter p b *
    MvPolynomial.eval (fun ij => ((boolSign (b ij.1) : ℝ) : ℂ) * Y ij) P
  rw [eval_signProjection, eval_signProjection, hprod, Finset.mul_sum]
  calc
    _ = ∑ b : Fin n → Bool, signCharacter p t * R (e b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have harg : (fun ij : Fin n × Fin n => ((boolSign (b ij.1) : ℝ) : ℂ) *
          (((signReal (a ij.1) : ℝ) : ℂ) * Y ij)) =
          fun ij => ((boolSign (e b ij.1) : ℝ) : ℂ) * Y ij := by
        funext ij
        simp only [e, Equiv.coe_fn_mk, boolSign_xor, ht, Complex.ofReal_mul]
        ring
      simp only [R, harg, hchar]
      rw [← mul_assoc, ← mul_assoc, mul_comm (signCharacter p t) (signCharacter p b),
        mul_assoc (signCharacter p b), signCharacter_mul_self, mul_one]
    _ = ∑ b : Fin n → Bool, signCharacter p t * R b :=
      Equiv.sum_comp e (fun b => signCharacter p t * R b)

/-- On the compact group, the polynomial evaluates to the character-weighted sum of the
sign translates. -/
theorem orthogonalEval_signProjection (p : Fin n → ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ)
    (k : Matrix.unitaryGroup (Fin n) ℝ) :
    orthogonalEval (signProjection p P) k =
      ∑ b : Fin n → Bool, signCharacter p b *
        orthogonalEval P (signDiagonal (fun i => boolSign (b i)) * k) := by
  rw [orthogonalEval, eval_signProjection]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (fun Y => signCharacter p b * MvPolynomial.eval Y P) (funext fun ij => ?_)
  change _ = (((Matrix.diagonal fun i => signReal (boolSign (b i))) *
    (k : Matrix (Fin n) (Fin n) ℝ)) ij.1 ij.2 : ℂ)
  rw [Matrix.diagonal_mul, signReal_boolSign, Complex.ofReal_mul]

/-! ## Row monomials -/

/-- The monomial `∏_l X_{l, c(l)}^{p_l}`, one entry from each row. -/
def rowPolynomial (p : Fin n → ℕ) (c : Fin n → Fin n) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∏ l, MvPolynomial.X (l, c l) ^ p l

theorem hasSignParity_rowPolynomial {χ : ℕ → ℝˣ → ℂ} (p : Fin n → ℕ)
    (hpar : ∀ (l : Fin n) (x : ℝˣ), χ l (signUnit x) = ((signReal x : ℝ) : ℂ) ^ p l)
    (c : Fin n → Fin n) : HasSignParity χ (rowPolynomial p c) := by
  intro a Y
  simp only [rowPolynomial, map_prod, map_pow, MvPolynomial.eval_X, mul_pow,
    Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun l _ => (hpar l (a l)).symm

/-- For exponents `p_l ≤ 1`, the row monomials have no common zero on `O(n)`:
`∑_c |∏_l k_{l,c(l)}^{p_l}| = ∏_l ∑_j |k_{lj}|^{p_l} ≥ 1`. -/
theorem one_le_sum_norm_orthogonalEval_rowPolynomial (p : Fin n → ℕ) (hp : ∀ l, p l ≤ 1)
    (k : Matrix.unitaryGroup (Fin n) ℝ) :
    1 ≤ ∑ c : Fin n → Fin n, ‖orthogonalEval (rowPolynomial p c) k‖ := by
  set M : Matrix (Fin n) (Fin n) ℝ := (k : Matrix (Fin n) (Fin n) ℝ) with hM
  have hrow (l : Fin n) : ∑ j, M l j * M l j = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp k.2) l) l
    simpa [Matrix.mul_apply, Matrix.one_apply_eq] using h
  have hle (l j : Fin n) : |M l j| ≤ 1 := by
    have h : M l j * M l j ≤ 1 := by
      rw [← hrow l]
      exact Finset.single_le_sum (f := fun j => M l j * M l j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [← abs_mul_abs_self] at h
    nlinarith [abs_nonneg (M l j)]
  have hfactor (l : Fin n) : 1 ≤ ∑ j, |M l j| ^ p l := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp l) with h | h
    · simp only [h, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos l).ne'
    · simp only [h, pow_one]
      calc (1 : ℝ) = ∑ j, M l j * M l j := (hrow l).symm
        _ ≤ ∑ j, |M l j| := Finset.sum_le_sum fun j _ => by
          rw [← abs_mul_abs_self]
          exact mul_le_of_le_one_left (abs_nonneg _) (hle l j)
  calc (1 : ℝ) ≤ ∏ l, ∑ j, |M l j| ^ p l := Finset.one_le_prod₀ fun l _ => hfactor l
    _ = ∑ c : Fin n → Fin n, ∏ l, |M l (c l)| ^ p l := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ c : Fin n → Fin n, ‖orthogonalEval (rowPolynomial p c) k‖ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [orthogonalEval, rowPolynomial, norm_prod, Complex.norm_real, hM]

/-! ## The upper triangular part of the compact picture -/

/-- For `g = b κ̂(g)` with `κ̂` the signed orthogonal part, `g κ̂(g)⁻¹` is upper triangular. -/
theorem isUpperTriangular_mul_inv_signedOrthogonalPart (g : Langlands.GeneralLinear n ℝ) :
    ((g * (Unitary.toUnits (signedOrthogonalPart g))⁻¹ : Langlands.GeneralLinear n ℝ) :
      Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular := by
  obtain ⟨a, u, k, hk, rfl⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (a i : ℝ) with hD
  set U : Matrix (Fin n) (Fin n) ℝ := ((u : Langlands.GeneralLinear n ℝ) :
    Matrix (Fin n) (Fin n) ℝ) with hU
  set κ : Matrix (Fin n) (Fin n) ℝ := (k : Matrix (Fin n) (Fin n) ℝ) with hκdef
  have hUup : U.IsUpperTriangular := u.2.1
  have hbup : (D * U).IsUpperTriangular := (Matrix.blockTriangular_diagonal _).mul hUup
  have hbdiag (l : Fin n) : (D * U) l l = a l := by
    rw [hD, Matrix.diagonal_mul, show U l l = 1 from u.2.2 l, mul_one]
  have hbne (l : Fin n) : (D * U) l l ≠ 0 := by rw [hbdiag]; exact (a l).ne_zero
  have hκ : κ * κᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hk
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hso : signedOrthogonal (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear n ℝ) *
      (u : Langlands.GeneralLinear n ℝ) * k : Langlands.GeneralLinear n ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i => signReal (a i)) * κ := by
    have h := signedOrthogonal_mul hbup hbne hκ
    simp only [hbdiag] at h
    exact h
  let β : Langlands.GeneralLinear n ℝ := Iwasawa.diagonalUnits a *
    (u : Langlands.GeneralLinear n ℝ) * Iwasawa.diagonalUnits (fun l => signUnit (a l))
  have hβval : (β : Matrix (Fin n) (Fin n) ℝ) =
      D * U * Matrix.diagonal (fun i => signReal (a i)) := by
    simp only [β, Units.val_mul]
    congr 1
    change Matrix.diagonal (fun i => ((signUnit (a i) : ℝˣ) : ℝ)) = _
    simp only [signUnit_val]
  have hβ : (Iwasawa.diagonalUnits a : Langlands.GeneralLinear n ℝ) *
      (u : Langlands.GeneralLinear n ℝ) * k *
        (Unitary.toUnits (signedOrthogonalPart ((Iwasawa.diagonalUnits a :
          Langlands.GeneralLinear n ℝ) * (u : Langlands.GeneralLinear n ℝ) * k)))⁻¹ = β := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp only [Units.val_mul]
    rw [hβval]
    change D * U * κ = D * U * Matrix.diagonal (fun i => signReal (a i)) *
      signedOrthogonal _
    rw [hso, Matrix.mul_assoc (D * U), ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => signReal (a i) * signReal (a i)) = fun _ => (1 : ℝ) := by
      funext i
      unfold signReal
      split_ifs <;> norm_num
    rw [h1, Matrix.diagonal_one, Matrix.one_mul]
  rw [hβ, hβval]
  exact hbup.mul (Matrix.blockTriangular_diagonal _)

end RealCompactPicture

end Langlands.NormalizedIntertwining.Archimedean
