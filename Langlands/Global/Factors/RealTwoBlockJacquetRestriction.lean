import Langlands.Global.Factors.RealTwoBlockJacquetSlices

/-! # Restriction of standard sections of `GL_(r+t+2)(ℝ)` to the two-block Levi subgroup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula

/-! ## The logarithmic diagonal -/

section Alpha

variable {n : ℕ}

theorem abs_det_unitaryCompact (k : unitaryCompact ℝ n) :
    |((k : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  have h := (mem_unitaryCompact_iff ℝ n (k : Langlands.GeneralLinear n ℝ)).mp k.property
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one,
    star_trivial] at h2
  have : |((k : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ 2 = 1 := by
    rw [sq_abs, sq, h2]
  nlinarith [abs_nonneg ((k : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ).det]

theorem sum_alpha (g : Langlands.GeneralLinear n ℝ) :
    ∑ i, alpha g i = Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det| := by
  have hg : (g : Matrix (Fin n) (Fin n) ℝ) = ((bpart g : Langlands.GeneralLinear n ℝ) :
      Matrix (Fin n) (Fin n) ℝ) * ((kpart g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Units.val_mul, bpart_mul_kpart]
  rw [hg, Matrix.det_mul, abs_mul, abs_det_unitaryCompact, mul_one,
    Matrix.det_of_isUpperTriangular (isPosUpper_bpart g).1, Finset.abs_prod,
    Real.log_prod (fun i _ => (abs_pos.mpr ((isPosUpper_bpart g).2 i).ne').ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_pos ((isPosUpper_bpart g).2 i)]
  rfl

/-- `standardSection_eq` with the normalization written out. -/
theorem standardSection_eq' (φ : Matrix.unitaryGroup (Fin n) ℝ → ℂ) (z : Fin n → ℂ)
    (g : Langlands.GeneralLinear n ℝ) :
    standardSection z φ g = Complex.exp (∑ i : Fin n, (alpha g i : ℂ) *
      (z i + (((n : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)))) * φ (kpartU g) :=
  standardSection_eq φ z g

end Alpha

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

theorem alpha_leviEmbedding_mul_zero (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2))
    (a : Fin (r + 1)) :
    alpha ((blockShape r t).leviEmbedding ℝ m * (k : G)) ((blockShape r t).index (0 : Fin 2) a) =
      alpha (m (0 : Fin 2)) a := by
  unfold alpha
  rw [bpart_leviEmbedding_mul, leviEmbedding_entry_zero]
  rfl

theorem alpha_leviEmbedding_mul_one (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2))
    (b : Fin (t + 1)) :
    alpha ((blockShape r t).leviEmbedding ℝ m * (k : G)) ((blockShape r t).index (1 : Fin 2) b) =
      alpha (m (1 : Fin 2)) b := by
  unfold alpha
  rw [bpart_leviEmbedding_mul, leviEmbedding_entry_one]
  rfl


theorem alpha_leviPair_mul_zero (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) (k : UN) (a : Fin (r + 1)) :
    alpha ((blockShape r t).leviEmbedding ℝ (leviPair m₁ m₂) * Unitary.toUnits k)
      ((blockShape r t).index (0 : Fin 2) a) = alpha m₁ a :=
  alpha_leviEmbedding_mul_zero (leviPair m₁ m₂) ⟨Unitary.toUnits k, k.property⟩ a

theorem alpha_leviPair_mul_one (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) (k : UN) (b : Fin (t + 1)) :
    alpha ((blockShape r t).leviEmbedding ℝ (leviPair m₁ m₂) * Unitary.toUnits k)
      ((blockShape r t).index (1 : Fin 2) b) = alpha m₂ b :=
  alpha_leviEmbedding_mul_one (leviPair m₁ m₂) ⟨Unitary.toUnits k, k.property⟩ b

/-- The half modulus of `diag(m₁, m₂)` in exponential form. -/
def halfModulusExp (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) : ℂ :=
  Complex.exp (((t + 1 : ℕ) : ℂ) / 2 * (Real.log |(m₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| : ℂ) -
    ((r + 1 : ℕ) : ℂ) / 2 * (Real.log |(m₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| : ℂ))

theorem halfModulusExp_eq (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    halfModulusExp m₁ m₂ = ((Real.sqrt (leviModulus ℝ r t (leviPair m₁ m₂)) : ℝ) : ℂ) := by
  have h0 : 0 < |(m₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| :=
    abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp m₁.isUnit).ne_zero
  have h1 : 0 < |(m₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| :=
    abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp m₂.isUnit).ne_zero
  have hδ : 0 < leviModulus ℝ r t (leviPair m₁ m₂) := leviModulus_pos _
  have hl : leviModulus ℝ r t (leviPair m₁ m₂) =
      |(m₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| ^ (t + 1) /
        |(m₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det| ^ (r + 1) := leviModulus_eq _
  rw [halfModulusExp, Real.sqrt_eq_rpow, ← Real.exp_log hδ, ← Real.exp_mul, hl,
    Real.log_div (pow_pos h0 _).ne' (pow_pos h1 _).ne', Real.log_pow, Real.log_pow,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem sum_mul_add_shift {n : ℕ} (α : Fin n → ℝ) (ζ : Fin n → ℂ) (c d : ℂ) :
    ∑ a : Fin n, (α a : ℂ) * (ζ a + (c - ((a : ℕ) : ℂ))) =
      (c - d) * ((∑ a, α a : ℝ) : ℂ) + ∑ a : Fin n, (α a : ℂ) * (ζ a + d - ((a : ℕ) : ℂ)) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Restriction to the Levi subgroup.** On `diag(m₁, m₂) k` with `k` orthogonal, a standard
section with concatenated exponents is the half modulus of `diag(m₁, m₂)` times the two block
exponentials and the profile at the orthogonal factor. -/
theorem standardSection_leviPair_mul (ζ₁ : Fin (r + 1) → ℂ) (ζ₂ : Fin (t + 1) → ℂ) (φ : UN → ℂ)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) (k : UN) :
    standardSection (blockCat ζ₁ ζ₂) φ
        ((blockShape r t).leviEmbedding ℝ (leviPair m₁ m₂) * Unitary.toUnits k) =
      halfModulusExp m₁ m₂ *
        (Complex.exp (∑ a : Fin (r + 1), (alpha m₁ a : ℂ) *
          (ζ₁ a + (((r + 1 : ℕ) : ℂ) - 1) / 2 - ((a : ℕ) : ℂ))) *
        Complex.exp (∑ b : Fin (t + 1), (alpha m₂ b : ℂ) *
          (ζ₂ b + (((t + 1 : ℕ) : ℂ) - 1) / 2 - ((b : ℕ) : ℂ))) *
        φ (compactLevi (kpartU m₁, kpartU m₂) * k)) := by
  rw [standardSection_eq', kpartU_leviEmbedding_mul, sum_blocks]
  simp only [alpha_leviPair_mul_zero, alpha_leviPair_mul_one, blockCat_index_zero,
    blockCat_index_one, index_zero_val, index_one_val]
  have e1 : ∀ b : Fin (t + 1), (alpha m₂ b : ℂ) *
      (ζ₂ b + ((((r + t + 2 : ℕ) : ℂ) - 1) / 2 - (((r + 1 + b : ℕ) : ℕ) : ℂ))) =
      (alpha m₂ b : ℂ) * (ζ₂ b + (((((r + t + 2 : ℕ) : ℂ) - 1) / 2 - ((r + 1 : ℕ) : ℂ)) - ((b : ℕ) : ℂ))) :=
    fun b => by push_cast; ring
  simp only [e1]
  rw [sum_mul_add_shift (alpha m₁) ζ₁ ((((r + t + 2 : ℕ) : ℂ) - 1) / 2) ((((r + 1 : ℕ) : ℂ) - 1) / 2),
    sum_mul_add_shift (alpha m₂) ζ₂ ((((r + t + 2 : ℕ) : ℂ) - 1) / 2 - ((r + 1 : ℕ) : ℂ))
      ((((t + 1 : ℕ) : ℂ) - 1) / 2), sum_alpha, sum_alpha, halfModulusExp]
  have c1 : (((r + t + 2 : ℕ) : ℂ) - 1) / 2 - (((r + 1 : ℕ) : ℂ) - 1) / 2 = ((t + 1 : ℕ) : ℂ) / 2 := by
    push_cast; ring
  have c2 : (((r + t + 2 : ℕ) : ℂ) - 1) / 2 - ((r + 1 : ℕ) : ℂ) - (((t + 1 : ℕ) : ℂ) - 1) / 2 =
      -(((r + 1 : ℕ) : ℂ) / 2) := by
    push_cast; ring
  rw [c1, c2]
  have hφ : φ (compactLevi (kpartU (leviPair m₁ m₂ (0 : Fin 2)), kpartU (leviPair m₁ m₂ (1 : Fin 2))) * k) =
      φ (compactLevi (kpartU m₁, kpartU m₂) * k) := rfl
  have key : ∀ A B C D : ℂ, Complex.exp (A + B + (C + D)) =
      Complex.exp (A + C) * (Complex.exp B * Complex.exp D) := by
    intro A B C D
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hφ, key, neg_mul, ← sub_eq_add_neg, mul_assoc]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
