import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.ResidueNormalization
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.LocalFactor.Ramification.Wintenberger.FieldClass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Converting the normalized order to norm bounds -/

noncomputable section

open ValuativeRel

namespace Langlands.Endoscopy.Weighted.LocalExp

open CharZeroLocalField LocalGalois

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem local_nonarchimedean :
    letI := localNormedField K
    NonarchimedeanRing K := by
  convert! ValuativeRel.nonarchimedeanRing K using 1
  exact Valuation.toTopologicalSpace_eq (valuation K)

theorem norm_pow_le_of_ord {p e : ℕ}
    (h : FML.ord K (p : K) = ((e : ℤ) : WithTop ℤ)) :
    letI := localNormedField K
    ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖ := by
  let := localNormedField K
  intro z hz
  have hn (a b : K) : ‖a‖ ≤ ‖b‖ ↔ FML.ord K b ≤ FML.ord K a := by
    rw [localNormedField_le, FML.ord_le_ord_iff, (valuation K).vle_iff_le]
  have hpos : 0 < FML.ord K z := by
    rw [← FML.ord_one K, ← not_le, ← hn, norm_one]
    exact hz.not_ge
  have hone : 1 ≤ FML.ord K z := by
    generalize FML.ord K z = t at hpos ⊢
    cases t with
    | top => simp
    | coe n => norm_cast at hpos ⊢
  rw [← norm_pow, hn, (FML.ord K).map_pow, h]
  simpa using nsmul_le_nsmul_right hone e

theorem residue_norm_lt_one :
    letI := localNormedField K
    ‖(residueChar K : K)‖ < 1 := by
  let := localNormedField K
  rw [← norm_one (α := K), ← not_le, localNormedField_le, map_one]
  exact (valuation_residueChar_lt_one K).not_ge

theorem exists_radius [CharZero K] :
    letI := localNormedField K
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ R ^ (residueChar K - 1) = ‖(residueChar K : K)‖ := by
  let := localNormedField K
  have hp := residueChar_prime K
  have hn : residueChar K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hpos : 0 < ‖(residueChar K : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨_, Real.rpow_pos_of_pos hpos _, ?_, Real.rpow_inv_natCast_pow hpos.le hn⟩
  exact Real.rpow_lt_one hpos.le (residue_norm_lt_one K) (by positivity)

end Langlands.Endoscopy.Weighted.LocalExp
