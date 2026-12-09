import Langlands.Global.FiniteAdelicLatticeHaar
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # Finite-place factors of the Gram normalization -/

noncomputable section

open Function MeasureTheory Module
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

local notation "valueAt" v:max d:max => ‖algebraMap ℚ (FiniteCompletion ℚ v) d‖

/-- The product of the square roots of the rational finite-place absolute values of a
nonzero scalar is the reciprocal square root of its real absolute value. -/
theorem finprod_sqrt_finitePlace_rat (d : ℚ) (hd : d ≠ 0) :
    (∏ᶠ v : FinitePlace ℚ, ENNReal.ofReal (Real.sqrt (valueAt v d))) =
      (ENNReal.ofReal (Real.sqrt |(d : ℝ)|))⁻¹ := by
  classical
  let e := (NumberField.FinitePlace.equivHeightOneSpectrum (K := ℚ)).symm
  have hfin : (fun v : FinitePlace ℚ => valueAt v d).HasFiniteMulSupport := by
    change (e ⁻¹' mulSupport (fun v : NumberField.FinitePlace ℚ => v d)).Finite
    exact (NumberField.FinitePlace.hasFiniteMulSupport hd).preimage e.injective.injOn
  let s := hfin.toFinset
  have hsub : mulSupport (fun v : FinitePlace ℚ => ENNReal.ofReal (Real.sqrt (valueAt v d))) ⊆ s := by
    intro v hv
    by_contra hvs
    have hvd : valueAt v d = 1 :=
      notMem_mulSupport.mp (fun h => hvs (hfin.mem_toFinset.mpr h))
    apply hv
    change ENNReal.ofReal (Real.sqrt (valueAt v d)) = 1
    rw [hvd, Real.sqrt_one, ENNReal.ofReal_one]
  have hprod : (∏ᶠ v : FinitePlace ℚ, valueAt v d) = |(d : ℝ)|⁻¹ := by
    calc
      _ = ∏ᶠ v : NumberField.FinitePlace ℚ, v d := finprod_comp_equiv e
      _ = _ := by simpa using NumberField.FinitePlace.prod_eq_inv_abs_norm hd
  have hdpos : 0 < Real.sqrt |(d : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr hd))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.sqrt_nonneg _),
    ← Real.sqrt_prod s (fun _ _ => norm_nonneg _),
    ← finprod_eq_prod_of_mulSupport_subset (fun v : FinitePlace ℚ => valueAt v d)
      (fun _ h => hfin.mem_toFinset.mpr h),
    hprod, Real.sqrt_inv, ENNReal.ofReal_inv_of_pos hdpos]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The finite-place factor for the volume of a lattice with a prescribed Gram
determinant. -/
def localGramVolumeFactor (v : FinitePlace ℚ) (d : ℚ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (valueAt v d))

/-- The squared product of the local factors is the inverse of the finite adelic
Gram weight. -/
theorem finprod_localGramVolumeFactor_sq (D : LinearMap.BilinForm ℚ V)
    (hD : D.Nondegenerate) {L : Submodule ℤ V} [Submodule.IsLattice ℚ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    (∏ᶠ v : FinitePlace ℚ, localGramVolumeFactor v (D.toMatrix (b.extendOfIsLattice ℚ)).det) ^ 2 =
      (adelicGramWeight D b)⁻¹ := by
  let d := (D.toMatrix (b.extendOfIsLattice ℚ)).det
  have hd : d ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.extendOfIsLattice ℚ)).mp hD
  change (∏ᶠ v : FinitePlace ℚ, ENNReal.ofReal (Real.sqrt (valueAt v d))) ^ 2 =
    (ENNReal.ofReal |(d : ℝ)|)⁻¹
  rw [finprod_sqrt_finitePlace_rat d hd, ← ENNReal.inv_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]

end Langlands.Global.RationalLattice
