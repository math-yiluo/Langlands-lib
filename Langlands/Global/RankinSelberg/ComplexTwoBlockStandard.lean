import Langlands.Global.RankinSelberg.ComplexTwoBlockLeviIwasawa
import Langlands.Global.RankinSelberg.ComplexCompactProfileFamily

/-! # Standard sections of `GL_N(ℂ)` on the two-block Levi

The standard section of exponent `q` and compact profile `φ` on `GL_N(ℂ)`, `N = r + t + 2`,
restricted to `m κ` with `m` in the two-block Levi and `κ` unitary, is `δ_P(m)^(1/2)` times the
tensor product of the standard sections of the two blocks, once `k ↦ φ(diag(k₁, k₂) κ)` is
written as a finite sum of products. Shifting the exponents by `s (t + 1)/N` on the first block
and by `-s (r + 1)/N` on the second multiplies this by Shahidi's height `δ_P(m)^(s/N)`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockStandard

open Langlands.Archimedean (unitaryCompact)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (extension extension_iwasawa phaseMatrix
  phaseOrthPart)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus normalizedAbs leviModulus_pos)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexCompactProfileFamily (standardSection)
open ComplexTwoBlockLeviIwasawa

/-- The half-sum `ρ_i = (n - 1)/2 - i` of the positive roots of `GL_n`. -/
def rhoVec (n : ℕ) (i : Fin n) : ℂ := ((n : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)

theorem standardSection_eq_extension {n : ℕ} (p : Fin n → ℂ)
    (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ) :
    standardSection p φ = extension (p + rhoVec n) φ := rfl

/-- A standard section on an Iwasawa decomposition, with the radial factors in exponential form. -/
theorem standardSection_iwasawa {n : ℕ} (p : Fin n → ℂ) (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ)
    (a : Fin n → ℂˣ) (u : Langlands.GeneralLinear.upperUnipotent n ℂ)
    (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    standardSection p φ (GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ) *
      Unitary.toUnits κ) =
      Complex.exp (∑ l, (p l + rhoVec n l) * (Real.log (‖(a l : ℂ)‖ ^ 2) : ℂ)) *
        φ (phaseMatrix a * κ) := by
  rw [standardSection_eq_extension, extension_iwasawa (k := Unitary.toUnits κ) _ φ a u κ.2,
    Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have hpos : (0 : ℝ) < ‖(a l : ℂ)‖ ^ 2 := by
    have := norm_pos_iff.mpr (a l).ne_zero
    positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
    mul_comm]
  rfl

/-- Standard sections are invariant under left translation by the upper unipotent group. -/
theorem standardSection_upper_mul {n : ℕ} (p : Fin n → ℂ) (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ)
    {v : Langlands.GeneralLinear n ℂ} (hv : v ∈ Langlands.GeneralLinear.upperUnipotent n ℂ)
    (g : Langlands.GeneralLinear n ℂ) :
    standardSection p φ (v * g) = standardSection p φ g := by
  obtain ⟨a, u, κ, rfl⟩ := exists_iwasawa_toUnits g
  obtain ⟨u'', hu''⟩ := Langlands.Archimedean.ComplexPrincipalSeriesExtension.exists_iwasawa_mul
    (fun _ => 1) a ⟨v, hv⟩ u
  have h1 : (GeneralLinear.Iwasawa.diagonalUnits (fun _ : Fin n => (1 : ℂˣ)) :
      Langlands.GeneralLinear n ℂ) = 1 := map_one _
  have ha : (fun i => (1 : ℂˣ) * a i) = a := funext fun i => one_mul _
  rw [h1, one_mul, ha] at hu''
  have hu2 : v * (GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ)) =
      GeneralLinear.Iwasawa.diagonalUnits a * (u'' : Langlands.GeneralLinear n ℂ) := hu''
  rw [← mul_assoc v, hu2, standardSection_iwasawa, standardSection_iwasawa]

/-! ### Determinants on the Iwasawa decomposition -/

theorem norm_det_iwasawa {n : ℕ} (a : Fin n → ℂˣ) (u : Langlands.GeneralLinear.upperUnipotent n ℂ)
    (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖((GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ) *
      Unitary.toUnits κ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ =
      ∏ l, ‖(a l : ℂ)‖ := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_toUnits,
    Langlands.Archimedean.ComplexMaximalParabolicIntegration.det_upperUnipotent, GeneralLinear.Iwasawa.diagonalUnits_val, det_diagonal, norm_one, mul_one,
    mul_one, norm_prod]

theorem log_normSq_det_iwasawa {n : ℕ} (a : Fin n → ℂˣ)
    (u : Langlands.GeneralLinear.upperUnipotent n ℂ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    Real.log (‖((GeneralLinear.Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear n ℂ) *
      Unitary.toUnits κ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ ^ 2) =
      ∑ l, Real.log (‖(a l : ℂ)‖ ^ 2) := by
  rw [norm_det_iwasawa, ← Finset.prod_pow, Real.log_prod]
  intro l _
  have := norm_pos_iff.mpr (a l).ne_zero
  positivity

/-! ### The block formula -/

/-- The exponent of `GL_N` obtained from the block exponents `q₁`, `q₂` shifted by
`s (t + 1)/N` and `-s (r + 1)/N`. -/
def twistExponent {r t : ℕ} (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (s : ℂ) :
    Fin (r + t + 2) → ℂ :=
  join (fun i => q₁ i + s * ((t + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ))
    (fun j => q₂ j - s * ((r + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ))

variable {r t : ℕ}

theorem log_leviModulus_leviOf (a₁ : Fin (r + 1) → ℂˣ)
    (u₁ : Langlands.GeneralLinear.upperUnipotent (r + 1) ℂ) (κ₁ : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (a₂ : Fin (t + 1) → ℂˣ) (u₂ : Langlands.GeneralLinear.upperUnipotent (t + 1) ℂ)
    (κ₂ : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    Real.log (leviModulus ℂ r t (leviOf
      (GeneralLinear.Iwasawa.diagonalUnits a₁ * (u₁ : Langlands.GeneralLinear (r + 1) ℂ) *
        Unitary.toUnits κ₁)
      (GeneralLinear.Iwasawa.diagonalUnits a₂ * (u₂ : Langlands.GeneralLinear (t + 1) ℂ) *
        Unitary.toUnits κ₂))) =
      ((t + 1 : ℕ) : ℝ) * ∑ i, Real.log (‖(a₁ i : ℂ)‖ ^ 2) -
        ((r + 1 : ℕ) : ℝ) * ∑ j, Real.log (‖(a₂ j : ℂ)‖ ^ 2) := by
  unfold leviModulus normalizedAbs
  change Real.log ((‖((GeneralLinear.Iwasawa.diagonalUnits a₁ *
      (u₁ : Langlands.GeneralLinear (r + 1) ℂ) * Unitary.toUnits κ₁ :
        Langlands.GeneralLinear (r + 1) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^
      Module.finrank ℝ ℂ) ^ (t + 1) /
    (‖((GeneralLinear.Iwasawa.diagonalUnits a₂ * (u₂ : Langlands.GeneralLinear (t + 1) ℂ) *
      Unitary.toUnits κ₂ : Langlands.GeneralLinear (t + 1) ℂ) :
        Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ Module.finrank ℝ ℂ) ^ (r + 1)) = _
  have h1 : (0 : ℝ) < ‖((GeneralLinear.Iwasawa.diagonalUnits a₁ *
      (u₁ : Langlands.GeneralLinear (r + 1) ℂ) * Unitary.toUnits κ₁ :
        Langlands.GeneralLinear (r + 1) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ := by
    rw [norm_det_iwasawa]
    exact Finset.prod_pos fun l _ => norm_pos_iff.mpr (a₁ l).ne_zero
  have h2 : (0 : ℝ) < ‖((GeneralLinear.Iwasawa.diagonalUnits a₂ *
      (u₂ : Langlands.GeneralLinear (t + 1) ℂ) * Unitary.toUnits κ₂ :
        Langlands.GeneralLinear (t + 1) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ := by
    rw [norm_det_iwasawa]
    exact Finset.prod_pos fun l _ => norm_pos_iff.mpr (a₂ l).ne_zero
  rw [Complex.finrank_real_complex, Real.log_div (by positivity) (by positivity),
    Real.log_pow _ (t + 1), Real.log_pow _ (r + 1), log_normSq_det_iwasawa, log_normSq_det_iwasawa]

theorem rhoVec_inl (i : Fin (r + 1)) :
    rhoVec (r + t + 2) (blockEquiv r t (Sum.inl i)) = rhoVec (r + 1) i + ((t + 1 : ℕ) : ℂ) / 2 := by
  simp only [rhoVec, blockEquiv_inl_val]
  push_cast
  ring

theorem rhoVec_inr (j : Fin (t + 1)) :
    rhoVec (r + t + 2) (blockEquiv r t (Sum.inr j)) = rhoVec (t + 1) j - ((r + 1 : ℕ) : ℂ) / 2 := by
  simp only [rhoVec, blockEquiv_inr_val]
  push_cast
  ring

/-- The exponent of the twisted standard section of `GL_N` on block-diagonal radial factors. -/
theorem sum_twistExponent (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (s : ℂ)
    (L₁ : Fin (r + 1) → ℝ) (L₂ : Fin (t + 1) → ℝ) :
    ∑ l, (twistExponent q₁ q₂ s l + rhoVec (r + t + 2) l) * ((join L₁ L₂ l : ℝ) : ℂ) =
      (s / ((r + t + 2 : ℕ) : ℂ) + 1 / 2) *
          ((((t + 1 : ℕ) : ℝ) * ∑ i, L₁ i - ((r + 1 : ℕ) : ℝ) * ∑ j, L₂ j : ℝ) : ℂ) +
        (∑ i, (q₁ i + rhoVec (r + 1) i) * (L₁ i : ℂ) +
          ∑ j, (q₂ j + rhoVec (t + 1) j) * (L₂ j : ℂ)) := by
  rw [sum_blockEquiv]
  simp only [twistExponent, join_inl, join_inr, rhoVec_inl, rhoVec_inr]
  have e1 : ∀ i, (q₁ i + s * ((t + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ) +
      (rhoVec (r + 1) i + ((t + 1 : ℕ) : ℂ) / 2)) * (L₁ i : ℂ) =
      (q₁ i + rhoVec (r + 1) i) * (L₁ i : ℂ) +
        (s / ((r + t + 2 : ℕ) : ℂ) + 1 / 2) * (((t + 1 : ℕ) : ℂ) * (L₁ i : ℂ)) := fun i => by ring
  have e2 : ∀ j, (q₂ j - s * ((r + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ) +
      (rhoVec (t + 1) j - ((r + 1 : ℕ) : ℂ) / 2)) * (L₂ j : ℂ) =
      (q₂ j + rhoVec (t + 1) j) * (L₂ j : ℂ) -
        (s / ((r + t + 2 : ℕ) : ℂ) + 1 / 2) * (((r + 1 : ℕ) : ℂ) * (L₂ j : ℂ)) := fun j => by ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun j _ => e2 j,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

/-- **Block formula.** If `φ(diag(x', y') κ) = ∑ αᵢ(x') βᵢ(y')`, the standard section of
`GL_N(ℂ)` with the twisted exponent at `diag(x, y) κ` is
`δ_P^(s/N) δ_P^(1/2) ∑ SS(q₁, αᵢ)(x) SS(q₂, βᵢ)(y)`. -/
theorem standardSection_twist_leviOf_mul {ι : Type*} (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ)
    (s : ℂ) (φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ)
    (κ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) (F : Finset ι)
    (α : ι → Matrix.unitaryGroup (Fin (r + 1)) ℂ → ℂ) (β : ι → Matrix.unitaryGroup (Fin (t + 1)) ℂ → ℂ)
    (hdec : ∀ x y, φ (diagU x y * κ) = ∑ i ∈ F, α i x * β i y)
    (x : Langlands.GeneralLinear (r + 1) ℂ) (y : Langlands.GeneralLinear (t + 1) ℂ) :
    standardSection (twistExponent q₁ q₂ s) φ
        ((blockShape r t).leviEmbedding ℂ (leviOf x y) * Unitary.toUnits κ) =
      Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
          (Real.log (leviModulus ℂ r t (leviOf x y)) : ℂ)) *
        ((Real.sqrt (leviModulus ℂ r t (leviOf x y)) : ℝ) : ℂ) *
        ∑ i ∈ F, standardSection q₁ (α i) x * standardSection q₂ (β i) y := by
  obtain ⟨a₁, u₁, κ₁, rfl⟩ := exists_iwasawa_toUnits x
  obtain ⟨a₂, u₂, κ₂, rfl⟩ := exists_iwasawa_toUnits y
  have hm : (blockShape r t).leviEmbedding ℂ (leviOf
      (GeneralLinear.Iwasawa.diagonalUnits a₁ * (u₁ : Langlands.GeneralLinear (r + 1) ℂ) *
        Unitary.toUnits κ₁)
      (GeneralLinear.Iwasawa.diagonalUnits a₂ * (u₂ : Langlands.GeneralLinear (t + 1) ℂ) *
        Unitary.toUnits κ₂)) * Unitary.toUnits κ =
      GeneralLinear.Iwasawa.diagonalUnits (join a₁ a₂) *
        ((blockShape r t).leviEmbedding ℂ (leviOf u₁.val u₂.val)) *
          Unitary.toUnits (diagU κ₁ κ₂ * κ) := by
    rw [diagonalUnits_join, map_mul Unitary.toUnits, toUnits_diagU, ← mul_assoc, ← map_mul,
      ← map_mul, ← leviOf_mul, ← leviOf_mul]
  have hv := leviOf_mem_upperUnipotent u₁.2 u₂.2
  rw [hm, standardSection_iwasawa (twistExponent q₁ q₂ s) φ (join a₁ a₂) ⟨_, hv⟩,
    ← mul_assoc, phaseMatrix_join, ← diagU_mul, hdec]
  simp only [standardSection_iwasawa]
  have hδ := log_leviModulus_leviOf a₁ u₁ κ₁ a₂ u₂ κ₂
  have hδpos := leviModulus_pos (K := ℂ) (r := r) (t := t) (leviOf
      (GeneralLinear.Iwasawa.diagonalUnits a₁ * (u₁ : Langlands.GeneralLinear (r + 1) ℂ) *
        Unitary.toUnits κ₁)
      (GeneralLinear.Iwasawa.diagonalUnits a₂ * (u₂ : Langlands.GeneralLinear (t + 1) ℂ) *
        Unitary.toUnits κ₂))
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδpos, Complex.ofReal_exp, hδ]
  have hjoin : ∀ l, Real.log (‖((join a₁ a₂ l : ℂˣ) : ℂ)‖ ^ 2) =
      join (fun i => Real.log (‖(a₁ i : ℂ)‖ ^ 2)) (fun j => Real.log (‖(a₂ j : ℂ)‖ ^ 2)) l :=
    fun l => join_apply_comp (fun z : ℂˣ => Real.log (‖(z : ℂ)‖ ^ 2)) a₁ a₂ l
  simp only [hjoin]
  rw [sum_twistExponent, Complex.exp_add, Complex.exp_add, Finset.mul_sum F, Finset.mul_sum F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, Complex.exp_add]
  push_cast
  ring_nf

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockStandard
