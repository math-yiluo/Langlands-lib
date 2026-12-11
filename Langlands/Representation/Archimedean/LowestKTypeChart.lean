import Langlands.Representation.Archimedean.LowestKTypeIwasawa
import Langlands.Representation.Archimedean.ComplexSwapJacquetNonvanishing

/-!
# The lowest `U(n)`-type vector along the rank-one chart

For a lowest `U(n)`-type vector `f` of the standard module of `b` (restriction to `U(n)` equal to
`κ ↦ M(P_σ κ)`), the function `z ↦ f((1 + z E_ji) P_σ⁻¹ w₀)` is
`M(w₀) (1 + |z|²)^β` with `β = -1 - (t_i - t_j) - |l_j - l_i|/2`, where `t`, `l` are the
exponents and weights of `b` and `j = i + 1`.
-/

noncomputable section

open Matrix Finset
open scoped ComplexConjugate

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct ComplexPermutation ComplexSwapJacquet
open Langlands.LocalFactor.Archimedean Langlands.GeneralLinear
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- The torus factor of the Iwasawa decomposition of `1 + z E_ji`. -/
def iwTorus (i j : Fin n) (z : ℂ) : Fin n → ℂˣ :=
  fun k => if k = i then (Units.mk0 (rho z : ℂ) (rho_ne_zero z))⁻¹
    else if k = j then Units.mk0 (rho z : ℂ) (rho_ne_zero z) else 1

/-- The unipotent factor `1 + z̄ E_ij`. -/
def iwUnipotent (i j : Fin n) (hj : (j : ℕ) = i + 1) (z : ℂ) : upperUnipotent n ℂ :=
  ⟨Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) (conj z), by
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · change Matrix.transvection i j (conj z) a b = 0
      have hab' : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      have hij : ¬(i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩
        have : (j : ℕ) < i := hab
        omega
      simp [Matrix.transvection, hab', hij]
    · change Matrix.transvection i j (conj z) k k = 1
      have hij : ¬(i = k ∧ j = k) := by
        rintro ⟨rfl, h⟩
        exact ne_of_val_eq_succ hj h.symm
      simp [Matrix.transvection, hij]⟩

/-- The unitary factor `κ(z)`. -/
def kapUnitary (i j : Fin n) (hij : i ≠ j) (z : ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨kap i j z, kap_mem_unitaryGroup i j hij z⟩

theorem lower_eq_iwasawa (i j : Fin n) (hj : (j : ℕ) = i + 1) (z : ℂ) :
    (Matrix.GeneralLinearGroup.transvection j i (ne_of_val_eq_succ hj).symm z :
        Langlands.GeneralLinear n ℂ) =
      Iwasawa.diagonalUnits (iwTorus i j z) *
        ((iwUnipotent i j hj z : upperUnipotent n ℂ) : Langlands.GeneralLinear n ℂ) *
          Unitary.toUnits (kapUnitary i j (ne_of_val_eq_succ hj) z) := by
  have hij := ne_of_val_eq_succ hj
  apply Units.ext
  change Matrix.transvection j i z = (Iwasawa.diagonalUnits (iwTorus i j z)).val *
    Matrix.transvection i j (conj z) * kap i j z
  have hfun : (fun a : Fin n => if a = i then ((rho z : ℂ))⁻¹ else if a = j then (rho z : ℂ)
      else 1) = fun a => ((iwTorus i j z a : ℂˣ) : ℂ) := by
    funext a
    simp only [iwTorus]
    split_ifs <;> simp
  rw [transvection_eq_iwasawa i j hij z, Iwasawa.diagonalUnits_val, diagFactor, hfun]

/-- The principal-series law along `1 + z E_ji`. -/
theorem apply_lower_mul {χ : ℕ → ℂˣ → ℂ} {h : Langlands.GeneralLinear n ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ n χ) (i j : Fin n) (hj : (j : ℕ) = i + 1) (z : ℂ)
    (k : Langlands.GeneralLinear n ℂ) :
    h ((Matrix.GeneralLinearGroup.transvection j i (ne_of_val_eq_succ hj).symm z :
        Langlands.GeneralLinear n ℂ) * k) =
      principalSeriesCharacter ℂ n χ (iwTorus i j z) *
        h (Unitary.toUnits (kapUnitary i j (ne_of_val_eq_succ hj) z) * k) := by
  rw [lower_eq_iwasawa i j hj z, mul_assoc]
  exact hh.2 _ _ _

theorem ofReal_rho_eq_exp (z : ℂ) :
    ((rho z : ℝ) : ℂ) = ((Real.exp (Real.log (rho z)) : ℝ) : ℂ) := by
  rw [Real.exp_log (rho_pos z)]

theorem ofReal_rho_inv_eq_exp (z : ℂ) :
    (((rho z : ℝ) : ℂ))⁻¹ = ((Real.exp (-Real.log (rho z)) : ℝ) : ℂ) := by
  rw [Real.exp_neg, Real.exp_log (rho_pos z)]
  push_cast
  rfl

/-- The modulus character on the torus factor. -/
theorem principalSeriesCharacter_iwTorus (b : Fin n → ComplexCharacterData) (i j : Fin n)
    (hij : i ≠ j) (z : ℂ) :
    principalSeriesCharacter ℂ n (complexPositionCharacter (List.ofFn b)) (iwTorus i j z) =
      Complex.exp ((Real.log (rho z) : ℂ) *
        ((2 * (b j).exponent - 2 * ((j : ℕ) : ℂ)) - (2 * (b i).exponent - 2 * ((i : ℕ) : ℂ)))) := by
  rw [principalSeriesCharacter_ofFn]
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase (univ.erase i) _ hj,
    Finset.prod_eq_one]
  · have hti : ((iwTorus i j z i : ℂˣ) : ℂ) = ((Real.exp (-Real.log (rho z)) : ℝ) : ℂ) := by
      simp only [iwTorus, ite_true, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact ofReal_rho_inv_eq_exp z
    have htj : ((iwTorus i j z j : ℂˣ) : ℂ) = ((Real.exp (Real.log (rho z)) : ℝ) : ℂ) := by
      simp only [iwTorus, Ne.symm hij, ite_false, ite_true, Units.val_mk0]
      exact ofReal_rho_eq_exp z
    rw [hti, htj, borelFactor_exp, borelFactor_exp, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro k hk
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    have : iwTorus i j z k = 1 := by simp [iwTorus, hki, hkj]
    rw [this, Units.val_one, borelFactor_one]

theorem minorWeight_mono (c : Fin n → ℕ) (e : ℤ) {p q : Fin n} (h : p ≤ q) :
    minorWeight c e p ≤ minorWeight c e q := by
  unfold minorWeight
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun j _ _ => Int.natCast_nonneg _) e
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  have := Fin.le_def.mp h
  omega

theorem zpow_rho_eq_exp (z : ℂ) (k : ℤ) :
    ((rho z : ℂ)) ^ k = Complex.exp ((k : ℂ) * (Real.log (rho z) : ℂ)) := by
  rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log (rho_pos z)]

theorem zpow_rho_inv_eq_exp (z : ℂ) (k : ℤ) :
    (((rho z : ℂ))⁻¹) ^ k = Complex.exp (-(k : ℂ) * (Real.log (rho z) : ℂ)) := by
  rw [_root_.inv_zpow', ← Int.cast_neg, ← zpow_rho_eq_exp]

/-- **The lowest `U(n)`-type vector along `1 + z E_ji`.** -/
theorem lowestVector_lower_value (b : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n))
    (c : Fin n → ℕ) (e : ℤ) (hw : ∀ i, (b (σ i)).weight = minorWeight c e i)
    (f : SF n (List.ofFn b)) (hf : IsLowestVector (List.ofFn b) σ c e f) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) (z : ℂ) :
    (f : Langlands.GeneralLinear n ℂ → ℂ)
        ((Matrix.GeneralLinearGroup.transvection j i (ne_of_val_eq_succ hj).symm z :
          Langlands.GeneralLinear n ℂ) * Unitary.toUnits (permUnitary σ.symm * revUnitary n)) =
      minorMonomial c e (wZero n) * Complex.exp ((Real.log (rho z) : ℂ) *
        ((2 * (b j).exponent - 2 * ((j : ℕ) : ℂ)) - (2 * (b i).exponent - 2 * ((i : ℕ) : ℂ)) -
          ((((b j).weight - (b i).weight).natAbs : ℤ) : ℂ))) := by
  have hij := ne_of_val_eq_succ hj
  rw [apply_lower_mul (Submodule.mem_inf.mp f.2).1 i j hj z, ← map_mul, hf]
  have hmat : (((permUnitary σ * (kapUnitary i j hij z * (permUnitary σ.symm * revUnitary n)) :
      Matrix.unitaryGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      kap (σ.symm i) (σ.symm j) z * wZero n := by
    change Equiv.Perm.permMatrix ℂ σ * (kap i j z * (Equiv.Perm.permMatrix ℂ σ.symm *
      Equiv.Perm.permMatrix ℂ Fin.revPerm)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_mul_kap_mul σ i j hij z]
  rw [hmat, principalSeriesCharacter_iwTorus b i j hij z]
  have hpq : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  have hwp : minorWeight c e (σ.symm i) = (b i).weight := by rw [← hw]; simp
  have hwq : minorWeight c e (σ.symm j) = (b j).weight := by rw [← hw]; simp
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hle : (b i).weight ≤ (b j).weight := by
      rw [← hwp, ← hwq]; exact minorWeight_mono c e hlt.le
    have habs : ((((b j).weight - (b i).weight).natAbs : ℤ) : ℂ) =
        ((b j).weight : ℂ) - ((b i).weight : ℂ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr hle)]
      push_cast; ring
    rw [minorMonomial_kap_mul_wZero c e hlt, hwp, hwq, zpow_rho_eq_exp, zpow_rho_inv_eq_exp, habs]
    rw [mul_comm (minorMonomial c e (wZero n)), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    ring
  · have hle : (b j).weight ≤ (b i).weight := by
      rw [← hwp, ← hwq]; exact minorWeight_mono c e hgt.le
    have habs : ((((b j).weight - (b i).weight).natAbs : ℤ) : ℂ) =
        ((b i).weight : ℂ) - ((b j).weight : ℂ) := by
      rw [Int.natCast_natAbs, abs_of_nonpos (sub_nonpos.mpr hle)]
      push_cast; ring
    rw [kap_swap _ _ hpq, minorMonomial_kap_mul_wZero c e hgt, rho_neg_conj, hwp, hwq,
      zpow_rho_eq_exp, zpow_rho_inv_eq_exp, habs]
    rw [mul_comm (minorMonomial c e (wZero n)), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    ring

end Langlands.Archimedean.LowestKType
