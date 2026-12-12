import Langlands.Analysis.BilinFormLaplacian
import Langlands.Analysis.RankOneNullCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The constant quadratic operator in rank-one null coordinates -/

set_option autoImplicit false

noncomputable section

open Module
open scoped BigOperators

namespace Langlands.Analysis

local notation "V" => Fin 3 → ℝ
local notation "b" => Pi.basisFun ℝ (Fin 3)

/-- The polarization on the split root triple with opposite-root pairing `c`. -/
def rankOneNullBilinForm (c : ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y : V => c * (x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2))
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem rankOneNullBilinForm_nondegenerate {c : ℝ} (hc : c ≠ 0) :
    (rankOneNullBilinForm c).Nondegenerate := by
  have hs : (rankOneNullBilinForm c).IsSymm := ⟨fun x y => by
    change c * (x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2) =
      c * (y 0 * x 1 + y 1 * x 0 + 2 * y 2 * x 2)
    ring⟩
  apply hs.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have h (y : V) : x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2 = 0 := by
    apply (mul_eq_zero.mp (hx y)).resolve_left hc
  funext i
  fin_cases i
  · simpa using h ![0, 1, 0]
  · simpa using h ![1, 0, 0]
  · have hlast := h ![0, 0, 1]
    simpa using hlast

private theorem rankOneNullBilinForm_dualBasis {c : ℝ} (hc : c ≠ 0) (i : Fin 3) :
    (rankOneNullBilinForm c).dualBasis (rankOneNullBilinForm_nondegenerate hc) b i =
      (![c⁻¹ • b 1, c⁻¹ • b 0, (2 * c)⁻¹ • b 2] : Fin 3 → V) i := by
  let B := rankOneNullBilinForm c
  let hB := rankOneNullBilinForm_nondegenerate hc
  apply (B.toDual hB).injective
  apply (b).ext
  intro j
  change B (B.dualBasis hB b i) (b j) =
    B ((![c⁻¹ • b 1, c⁻¹ • b 0, (2 * c)⁻¹ • b 2] : Fin 3 → V) i) (b j)
  rw [B.apply_dualBasis_left hB b i j]
  fin_cases i <;> fin_cases j <;> simp [B, rankOneNullBilinForm, hc]
  field_simp

private theorem hasDerivAt_triple_first (u v y : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, v, y] : V)) (b 0) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [hasDerivAt_const]
  exact hasDerivAt_id u

private theorem hasDerivAt_triple_second (u v y : ℝ) :
    HasDerivAt (fun t : ℝ => (![u, t, y] : V)) (b 1) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [hasDerivAt_const]
  exact hasDerivAt_id v

private theorem hasDerivAt_triple_third (u v y : ℝ) :
    HasDerivAt (fun z : ℝ => (![u, v, z] : V)) (b 2) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [hasDerivAt_const]
  exact hasDerivAt_id y

private theorem rankOneNullWave_eq_hessian (F : V → ℂ) (hF : ContDiff ℝ 2 F)
    (u v y : ℝ) :
    rankOneNullWave (fun s t z => F ![s, t, z]) u v y =
      4 • fderiv ℝ (fderiv ℝ F) ![u, v, y] (b 0) (b 1) +
        fderiv ℝ (fderiv ℝ F) ![u, v, y] (b 2) (b 2) := by
  have hd := hF.differentiable (by norm_num)
  have hd' := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hv (s : ℝ) : deriv (fun t => F ![s, t, y]) v = fderiv ℝ F ![s, v, y] (b 1) :=
    ((hd _).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_triple_second s v y)).deriv
  have hy : deriv (fun z => F ![u, v, z]) = fun z => fderiv ℝ F ![u, v, z] (b 2) :=
    funext fun z => ((hd _).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_triple_third u v z)).deriv
  have hmix := (((ContinuousLinearMap.apply ℝ ℂ (b 1)).hasFDerivAt.comp _
    (hd' ![u, v, y]).hasFDerivAt).comp_hasDerivAt u (hasDerivAt_triple_first u v y)).deriv
  have hyy := (((ContinuousLinearMap.apply ℝ ℂ (b 2)).hasFDerivAt.comp _
    (hd' ![u, v, y]).hasFDerivAt).comp_hasDerivAt y (hasDerivAt_triple_third u v y)).deriv
  unfold rankOneNullWave
  simp_rw [hv, hy]
  change deriv (fun s => fderiv ℝ F ![s, v, y] (b 1)) u =
    fderiv ℝ (fderiv ℝ F) ![u, v, y] (b 0) (b 1) at hmix
  change deriv (fun z => fderiv ℝ F ![u, v, z] (b 2)) y =
    fderiv ℝ (fderiv ℝ F) ![u, v, y] (b 2) (b 2) at hyy
  rw [hmix, hyy, nsmul_eq_mul, Nat.cast_ofNat]

/-- Contracting the Hessian with the inverse triple form gives the null wave
operator divided by twice the opposite-root pairing. -/
theorem bilinFormLaplacian_rankOneNullBilinForm {c : ℝ} (hc : c ≠ 0)
    (F : V → ℂ) (hF : ContDiff ℝ 2 F) (u v y : ℝ) :
    bilinFormLaplacian (rankOneNullBilinForm c) (rankOneNullBilinForm_nondegenerate hc) b
        F ![u, v, y] =
      (2 * c)⁻¹ • rankOneNullWave (fun s t z => F ![s, t, z]) u v y := by
  unfold bilinFormLaplacian
  simp only [iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last, rankOneNullBilinForm_dualBasis hc,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    map_smul, smul_apply]
  rw [rankOneNullWave_eq_hessian F hF]
  have hs := (hF.contDiffAt (x := ![u, v, y])).isSymmSndFDerivAt (by norm_num)
  let D := fderiv ℝ (fderiv ℝ F) ![u, v, y]
  change c⁻¹ • D (b 1) (b 0) + c⁻¹ • D (b 0) (b 1) + D ((2 * c)⁻¹ • b 2) (b 2) =
    (2 * c)⁻¹ • (4 • D (b 0) (b 1) + D (b 2) (b 2))
  have hswap : D (b 1) (b 0) = D (b 0) (b 1) := hs (b 1) (b 0)
  rw [hswap]
  simp only [map_smul, smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hc]
  ring

end Langlands.Analysis
