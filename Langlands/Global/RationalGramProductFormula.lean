import Langlands.Global.SimilitudeLocalSplitTraceHaar
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # The product formula for rational trace Gram factors -/

noncomputable section

open Function MeasureTheory Module
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

/-- The real density factor attached to a rational Gram determinant. -/
def realRationalGramFactor (d : ℚ) : ℝ≥0 :=
  NNReal.sqrt (Real.toNNReal |(d : ℝ)|)

theorem realRationalGramFactor_pos {d : ℚ} (hd : d ≠ 0) : 0 < realRationalGramFactor d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  exact NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr (abs_pos.mpr hdR))

private local instance (priority := high) (v : FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
    (NumberField.RingOfIntegers ℚ) ℚ v

private local instance (v : FinitePlace ℚ) : NontriviallyNormedField (FiniteCompletion ℚ v) :=
  Langlands.Shimura.completionNormedField v

/-- The finite density factor attached to a rational Gram determinant. -/
def finiteRationalGramFactor (v : FinitePlace ℚ) (d : ℚ) : ℝ≥0 :=
  NNReal.sqrt ‖algebraMap ℚ (FiniteCompletion ℚ v) d‖₊

/-- The archimedean Gram factor cancels the product of the finite factors. -/
theorem hasProd_finiteRationalGramFactor {d : ℚ} (hd : d ≠ 0) :
    HasProd (fun v => finiteRationalGramFactor v d) (realRationalGramFactor d)⁻¹ := by
  classical
  let e : FinitePlace ℚ ≃ NumberField.FinitePlace ℚ :=
    NumberField.FinitePlace.equivHeightOneSpectrum.symm
  let hsupport := NumberField.FinitePlace.hasFiniteMulSupport hd
  let s := hsupport.toFinset
  have hprod : ∏ w ∈ s, w d = |(d : ℝ)|⁻¹ := by
    rw [← finprod_eq_prod_of_mulSupport_subset (fun w : NumberField.FinitePlace ℚ => w d) (s := s)
      (fun w hw => hsupport.mem_toFinset.mpr hw),
      NumberField.FinitePlace.prod_eq_inv_abs_norm hd, Algebra.norm_self, MonoidHom.id_apply,
      Rat.cast_inv, Rat.cast_abs]
  have hprodNN : ∏ w ∈ s, Real.toNNReal (w d) = (Real.toNNReal |(d : ℝ)|)⁻¹ := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_prod, NNReal.coe_inv, Real.coe_toNNReal _ (apply_nonneg _ _),
      Real.coe_toNNReal _ (abs_nonneg _)] using hprod
  have h : HasProd (fun w : NumberField.FinitePlace ℚ => Real.toNNReal (w d))
      (Real.toNNReal |(d : ℝ)|)⁻¹ := by
    rw [← hprodNN]
    refine hasProd_prod_of_ne_finset_one fun w hw => ?_
    have heq : w d = 1 := notMem_mulSupport.mp fun h => hw (hsupport.mem_toFinset.mpr h)
    rw [heq, Real.toNNReal_one]
  have hsqrt := h.map NNReal.sqrtHom NNReal.continuous_sqrt
  have hplaces := e.hasProd_iff.mpr hsqrt
  rw [show NNReal.sqrtHom (Real.toNNReal |(d : ℝ)|)⁻¹ =
    (realRationalGramFactor d)⁻¹ from NNReal.sqrt_inv _] at hplaces
  refine hplaces.congr_fun fun v => ?_
  symm
  change NNReal.sqrt (Real.toNNReal (e v d)) =
    NNReal.sqrt ‖algebraMap ℚ (FiniteCompletion ℚ v) d‖₊
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (apply_nonneg _ _)]
  exact NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply v d

open Langlands.Algebra Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]

/-- Base change to the reals gives the archimedean density factor of the rational basis. -/
theorem realRationalGramFactor_eq_sqrt_det_baseChange
    (P : Submodule ℚ B) {n : ℕ} (b : Basis (Fin n) ℚ P) :
    let bR := (b.baseChange ℝ).map (Submodule.toBaseChange.toLinearEquiv ℝ P)
    (realRationalGramFactor (((regularTraceForm ℚ B).restrict P).toMatrix b).det : ℝ) =
      Real.sqrt |(((regularTraceForm ℝ (ℝ ⊗[ℚ] B)).restrict (P.baseChange ℝ)).toMatrix bR).det| := by
  dsimp only
  rw [det_regularTraceForm_restrict_baseChange, realRationalGramFactor, Real.coe_sqrt,
    Real.coe_toNNReal _ (abs_nonneg _)]
  rfl

/-- The finite trace Haar masses of the coordinate lattices from a rational
basis have product the inverse real trace Gram factor of that basis. -/
theorem hasProd_localSubspaceTraceHaar_coordinateMass
    (P : Submodule ℚ B) {n : ℕ} (b : Basis (Fin n) ℚ P)
    (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) :
    HasProd (fun v : FinitePlace ℚ => (localSubspaceTraceHaar v P hP
      (localCoordinateLattice v ((b.baseChange (FiniteCompletion ℚ v)).map
        (Submodule.toBaseChange.toLinearEquiv (FiniteCompletion ℚ v) P)))).toNNReal)
      (realRationalGramFactor (((regularTraceForm ℚ B).restrict P).toMatrix b).det)⁻¹ := by
  let d := (((regularTraceForm ℚ B).restrict P).toMatrix b).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hP
  refine (hasProd_finiteRationalGramFactor hd).congr_fun fun v => ?_
  let K := FiniteCompletion ℚ v
  let bK := (b.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K P)
  have hv := (localSubspaceTraceHaar_spec v P hP).2 n bK
  have hdet : ((localSubspaceTraceForm v P).toMatrix bK).det = algebraMap ℚ K d :=
    det_regularTraceForm_restrict_baseChange P b
  rw [hdet] at hv
  change (localSubspaceTraceHaar v P hP (localCoordinateLattice v bK)).toNNReal =
    finiteRationalGramFactor v d
  have hcoe : (finiteRationalGramFactor v d : ℝ) = Real.sqrt ‖algebraMap ℚ K d‖ :=
    Real.coe_sqrt
  rw [hv, ← hcoe, ENNReal.ofReal_coe_nnreal]
  simp

end Langlands.Global.RationalLattice
