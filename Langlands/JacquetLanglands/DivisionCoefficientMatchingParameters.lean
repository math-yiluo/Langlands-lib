import Langlands.JacquetLanglands.DivisionCutoffCoefficient
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction

/-! # Inverse classes and cutoff intervals in local Jacquet–Langlands matching -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.CentralSimple
open scoped TensorProduct

universe u

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}

/-- Taking inverses preserves correspondence of regular classes. -/
theorem Corresponds.inv [CharZero F] {g : GeneralLinear n F} {x : Dˣ}
    (h : Corresponds F D g x) : Corresponds F D g⁻¹ x⁻¹ := by
  classical
  have hn := h.eq_reducedDegree
  subst n
  let L := finiteGaloisSplittingField F D
  let e := finiteGaloisSplittingChart F D
  let f := (e.toAlgHom.restrictScalars F).comp
    (Algebra.TensorProduct.includeRight (R := F) (A := L) (B := D))
  let d := reducedDegree F D
  let mD : Dˣ →* GeneralLinear d L := Units.map f.toMonoidHom
  let mG : GeneralLinear d F →* GeneralLinear d L := Matrix.GeneralLinearGroup.map (algebraMap F L)
  have hG (y : GeneralLinear d F) : (mG y).val.charpoly =
      y.val.charpoly.map (algebraMap F L) := Matrix.charpoly_map _ _
  have hD (y : Dˣ) : (mD y).val.charpoly =
      (reducedCharpoly F D y.val).map (algebraMap F L) :=
    (reducedCharpoly_map_chart F D e y.val).symm
  have hpoly : (mG g).val.charpoly = (mD x).val.charpoly := by
    rw [hG, hD, h.2.2]
  have hdet : (mG g).val.det = (mD x).val.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hpoly]
  have hRev : (mG g).val.charpolyRev = (mD x).val.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hpoly]
  have hpolyInv : (g⁻¹ : GeneralLinear d F).val.charpoly = reducedCharpoly F D (x⁻¹ : Dˣ).val := by
    apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
    rw [← hG, ← hD, mG.map_inv, mD.map_inv, Matrix.coe_units_inv, Matrix.coe_units_inv,
      Matrix.charpoly_inv _ (mG g).isUnit, Matrix.charpoly_inv _ (mD x).isUnit,
      hdet, hRev]
  have hreg : IsRegularSemisimple g⁻¹ := BaseChange.isRegularSemisimple_inv h.1.1
  refine (corresponds_iff F D _ _).mpr ⟨hreg, ?_, hpolyInv⟩
  unfold IsRegularSemisimple at hreg
  unfold IsRegular
  rwa [← hpolyInv]

open BaseChange.PeriodicWindow BaseChange.SupercuspidalCutoff

/-- The order cutoffs for split and division inverse coefficients give the same
indicator value at corresponding elements. -/
theorem Corresponds.mem_coefficientWindow_iff [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {g : GeneralLinear n F} {x : Dˣ}
    (h : Corresponds F D g x) :
    x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 ↔
      g ∈ window detOrd n 0 := by
  have hn := h.eq_reducedDegree
  have hpos : 0 < n := hn ▸ reducedDegree_pos F D
  have hdim : Module.finrank F D = n * n := by
    rw [hn]
    exact (reducedNorm_degree_spec F D).2
  rw [mem_window, mem_window, zero_add, zero_add, DivisionCutoff.ord_eq_degree_mul_detOrd F D h,
    hdim, Nat.cast_mul]
  have hlt : (0 : ℤ) < n := by exact_mod_cast hpos
  have hleft : (0 : ℤ) ≤ (n : ℤ) * detOrd g ↔ 0 ≤ detOrd g := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hlt :
      (n : ℤ) * 0 ≤ (n : ℤ) * detOrd g ↔ 0 ≤ detOrd g)
  exact and_congr hleft (mul_lt_mul_iff_right₀ hlt)

end Langlands.JacquetLanglands
