import Langlands.Covering.KazhdanPatterson.KPComplexJacquetDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPComplexFlatFamily

/-! # Common shifts of the continued rank-two Jacquet integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPComplexOpenCell

open Langlands.Archimedean Langlands.GeneralLinear
open private gramRatio_mul_jacquetPoint_rankTwo from
  Langlands.Covering.KazhdanPatterson.KPComplexJacquetDeterminantTwist

local notation "P" => (Fin 2 → ℂ)
local notation "G" => (Langlands.GeneralLinear 2 ℂ)
local notation "Coordinates" => (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ)

private theorem principalSeriesCharacter_add_const (k : Fin 2 → ℤ) (s : P)
    (z : ℂ) (a : Fin 2 → ℂˣ) (ha : ‖(a 0 : ℂ)‖ ^ 2 * ‖(a 1 : ℂ)‖ ^ 2 = 1) :
    principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k (fun i => s i + z)) a =
      principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k s) a := by
  have hpow : (∏ i : Fin 2, ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ z) = 1 := by
    rw [Fin.prod_univ_two, ← Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _),
      ← Complex.ofReal_mul, ha, Complex.ofReal_one, Complex.one_cpow]
  conv_rhs => rw [← mul_one (principalSeriesCharacter _ _ _ a), ← hpow]
  unfold principalSeriesCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (a i).ne_zero)
  rw [kpComplexCharacterFamily_apply, kpComplexCharacterFamily_apply, kpComplexCharacter,
    kpComplexCharacter, Complex.cpow_add _ _ hne]
  ring

/-- The determinant of the argument of a rank-two Jacquet integrand has norm one,
so the flat section evaluated there is unchanged by a common parameter shift. -/
theorem flatFamily_jacquetPoint_add_const {k : Fin 2 → ℤ} {F : P → G → ℂ}
    (hF : IsKPComplexFlatFamily k F) (s : P) (z : ℂ) (x : Coordinates) :
    F (fun i => s i + z) (jacquetPoint x) = F s (jacquetPoint x) := by
  obtain ⟨a, u, κ, hκ, he⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary
    (jacquetPoint x)
  have ha (i : Fin 2) : gramRatio i (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) =
      ‖(a i : ℂ)‖ ^ 2 := by
    rw [he, Units.val_mul, gramRatio_borel_mul, gramRatio_unitary _ hκ, mul_one,
      Complex.normSq_eq_norm_sq]
  have hprod : ‖(a 0 : ℂ)‖ ^ 2 * ‖(a 1 : ℂ)‖ ^ 2 = 1 := by
    rw [← ha 0, ← ha 1]
    exact gramRatio_mul_jacquetPoint_rankTwo x
  rw [he, (hF.1 _).2 a u κ, (hF.1 s).2 a u κ, hF.2 _ s κ hκ,
    principalSeriesCharacter_add_const k s z a hprod]

/-- The common-shift identity extends to the entire Jacquet value of every
flat family by uniqueness from the open dominant chamber. -/
theorem entireJacquetContinuation_add_const {k : Fin 2 → ℤ} {F : P → G → ℂ}
    {J : P → (G → ℂ) →ₗ[ℂ] ℂ} (hJ : IsKPComplexEntireJacquetContinuation k J)
    (hF : IsKPComplexFlatFamily k F) (s : P) (z : ℂ) :
    J (fun i => s i + z) (F (fun i => s i + z)) = J s (F s) := by
  let shift (t : P) : P := fun i => t i + z
  have hshift : Differentiable ℂ shift := by unfold shift; fun_prop
  obtain ⟨hd, he⟩ := hJ F hF
  refine congrFun (eq_of_differentiable_of_eqOn_dominant (hd.comp hshift) hd ?_) s
  intro t ht
  have ht' : shift t ∈ kpComplexDominantRegion 2 := by
    intro i j hij
    simpa only [shift, add_sub_add_right_eq_sub] using ht i j hij
  rw [Function.comp_apply, he _ ht', he _ ht]
  unfold kpComplexCoordinateJacquetIntegral
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg (_ * ·) (flatFamily_jacquetPoint_add_const hF t z x)

end Langlands.KazhdanPatterson.KPComplexOpenCell
