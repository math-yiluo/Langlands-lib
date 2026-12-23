import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationConjugacy
import Langlands.Global.RationalAdelicLattice
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Finite adelic integral conjugacy for the quarter turn -/

noncomputable section

open scoped MatrixGroups
open Langlands.Global Matrix SpecialLinearGroup

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

local notation "𝔸f" => FiniteAdeles ℚ
local notation "Ẑ" => integralFiniteAdeles ℚ
local notation "ϕ" => algebraMap ℚ (FiniteAdeles ℚ)
local notation "ι₀" => Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeles ℚ))

/-- The finite integral condition in the defining representation. -/
def IntegralEntries (x : SL(2, 𝔸f)) : Prop := RationalLattice.IsIntegral x.1

theorem IntegralEntries.mul {x y : SL(2, 𝔸f)} (hx : IntegralEntries x) (hy : IntegralEntries y) :
    IntegralEntries (x * y) := RationalLattice.IsIntegral.mul hx hy

theorem IntegralEntries.inv {x : SL(2, 𝔸f)} (hx : IntegralEntries x) :
    IntegralEntries x⁻¹ := by
  unfold IntegralEntries
  rw [coe_inv, adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> exact hx _ _

private theorem det_integral {A : Matrix (Fin 2) (Fin 2) 𝔸f} (hA : RationalLattice.IsIntegral A) :
    A.det ∈ Ẑ := by
  rw [det_fin_two]
  exact Subring.sub_mem _ (Subring.mul_mem _ (hA _ _) (hA _ _)) (Subring.mul_mem _ (hA _ _) (hA _ _))

private theorem rat_unit_sq {d : ℚ} {w : 𝔸f} (hd : ϕ d ∈ Ẑ) (hw : w ∈ Ẑ)
    (he : ϕ d * w = 1) : d * d = 1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at he
    let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
    have hv := congrArg (fun z : 𝔸f => z v) he
    exact zero_ne_one (show (0 : v.adicCompletion ℚ) = 1 from hv)
  have hi : ϕ d⁻¹ = w := by
    calc
      _ = ϕ d⁻¹ * (ϕ d * w) := by rw [he, mul_one]
      _ = w := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd0, map_one, one_mul]
  obtain ⟨a, ha⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles hd
  obtain ⟨b, hb⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles (q := d⁻¹) (hi.symm ▸ hw)
  have hab : a * b = 1 := by
    have hab' : (a : ℚ) * b = 1 := by rw [ha, hb, mul_inv_cancel₀ hd0]
    exact_mod_cast hab'
  have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
  obtain ⟨u, rfl⟩ := hu
  rw [← ha]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

set_option maxHeartbeats 600000 in
/-- A rational oriented basis for a unimodular finite adelic lattice. -/
theorem exists_oriented_basis (X : SL(2, 𝔸f)) :
    ∃ B : SL(2, ℚ), IntegralEntries (X⁻¹ * ι₀ B) := by
  obtain ⟨B, W, _, hW, hXB, he⟩ := RationalLattice.exists_rat_mul_integral X.1
    (by rw [X.property]; exact isUnit_one)
  have hinv : X.1⁻¹ = (X⁻¹).1 := by
    apply Matrix.inv_eq_left_inv
    rw [← coe_mul, inv_mul_cancel, coe_one]
  rw [hinv] at hXB
  have hd := det_integral hXB
  have hdet : (B.map ϕ).det = ϕ B.det := ((ϕ).map_det B).symm
  rw [det_mul, (X⁻¹).property, one_mul, hdet] at hd
  have hw := congrArg Matrix.det he
  rw [X.property, det_mul, hdet] at hw
  have hsq := rat_unit_sq hd (det_integral hW) hw.symm
  let D : Matrix (Fin 2) (Fin 2) ℚ := !![B.det, 0; 0, 1]
  have hD : RationalLattice.IsIntegral (D.map ϕ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D, hd]
  let A : SL(2, ℚ) := ⟨B * D, by rw [det_mul]; simpa [D, det_fin_two] using hsq⟩
  refine ⟨A, ?_⟩
  change RationalLattice.IsIntegral ((X⁻¹).1 * (ϕ).mapMatrix (B * D))
  rw [map_mul, ← mul_assoc]
  exact hXB.mul hD

/-- Rational integrality in a suitable oriented basis from a finite adelic one. -/
theorem integral_rational_conjugate (x : SL(2, ℚ)) (X : SL(2, 𝔸f))
    (hi : IntegralEntries (X⁻¹ * ι₀ x * X)) :
    ∃ B : SL(2, ℚ), ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      A.map (Int.cast : ℤ → ℚ) = (B⁻¹ * x * B).1 := by
  obtain ⟨B, hB⟩ := exists_oriented_basis X
  have hm := (hB.inv.mul hi).mul hB
  have he : (X⁻¹ * ι₀ B)⁻¹ * (X⁻¹ * ι₀ x * X) * (X⁻¹ * ι₀ B) = ι₀ (B⁻¹ * x * B) := by
    rw [map_mul, map_mul, map_inv]
    group
  rw [he] at hm
  exact ⟨B, RationalLattice.exists_int_of_isIntegral (M := (B⁻¹ * x * B).1) hm⟩

theorem isConj_rotation_of_adelic (x : SL(2, ℚ)) (X : SL(2, 𝔸f))
    (hi : IntegralEntries (X⁻¹ * ι₀ x * X))
    (hr : IsConj (rotation ℝ) (SpecialLinearGroup.map (algebraMap ℚ ℝ) x)) :
    IsConj (rotation ℚ) x := by
  obtain ⟨B, hB⟩ := integral_rational_conjugate x X hi
  have he : IsConj x (B⁻¹ * x * B) := isConj_iff.mpr ⟨B⁻¹, by rw [inv_inv]⟩
  exact (isConj_rotation_of_integral _ hB
    (hr.trans ((SpecialLinearGroup.map (algebraMap ℚ ℝ)).map_isConj he))).trans he.symm

end Langlands.Stabilization.Geometric.Descent.SL2Pair
