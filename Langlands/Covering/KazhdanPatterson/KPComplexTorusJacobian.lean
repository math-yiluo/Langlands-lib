import Langlands.Global.RankinSelberg.ComplexJacquetChamberIntertwiner
import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence
import Langlands.Representation.Whittaker.Iwasawa

/-!
# Torus conjugation on the complex upper unipotent group
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open GeneralLinear (upperUnipotent UpperEntryPair upperEntryCoordinates upperEntryCoordinates_apply
  upperEntryProductMeasure)
open HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)

variable {d : ℕ}

local instance torusJacobianNMeasurable (d : ℕ) : MeasurableSpace (upperUnipotent d ℂ) := borel _
local instance torusJacobianNBorel (d : ℕ) : BorelSpace (upperUnipotent d ℂ) := ⟨rfl⟩

theorem diagonalUnits_inv_conj_mem (a : Fin d → ℂˣ) (u : upperUnipotent d ℂ) :
    GeneralLinear.Iwasawa.diagonalUnits a⁻¹ * u.val * GeneralLinear.Iwasawa.diagonalUnits a ∈
      upperUnipotent d ℂ := by
  obtain ⟨hut, hdiag⟩ := u.2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (GeneralLinear.Iwasawa.diagonalUnits a⁻¹ * u.val * GeneralLinear.Iwasawa.diagonalUnits a) i j = 0
    rw [GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply]
    have h : u.val i j = 0 := hut hij
    rw [h]
    simp
  · rw [GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply, hdiag i]
    simp

/-- Conjugation `u ↦ t⁻¹ u t` of the upper unipotent group by `t = diag(a)`. -/
def conjDiag (a : Fin d → ℂˣ) (u : upperUnipotent d ℂ) : upperUnipotent d ℂ :=
  ⟨GeneralLinear.Iwasawa.diagonalUnits a⁻¹ * u.val * GeneralLinear.Iwasawa.diagonalUnits a,
    diagonalUnits_inv_conj_mem a u⟩

theorem conjDiag_val (a : Fin d → ℂˣ) (u : upperUnipotent d ℂ) :
    (conjDiag a u).val =
      (GeneralLinear.Iwasawa.diagonalUnits a : Langlands.GeneralLinear d ℂ)⁻¹ * u.val *
        GeneralLinear.Iwasawa.diagonalUnits a := by
  change GeneralLinear.Iwasawa.diagonalUnits a⁻¹ * u.val * GeneralLinear.Iwasawa.diagonalUnits a = _
  rw [map_inv]

/-- The coordinate scaling `x_{ij} ↦ a_i⁻¹ a_j x_{ij}`. -/
def entryScale (a : Fin d → ℂˣ) (ij : UpperEntryPair d) : ℂˣ := (a ij.1.1)⁻¹ * a ij.1.2

theorem upperEntryCoordinates_conjDiag (a : Fin d → ℂˣ) (u : upperUnipotent d ℂ)
    (ij : UpperEntryPair d) :
    upperEntryCoordinates d (conjDiag a u) ij = (entryScale a ij : ℂ) * upperEntryCoordinates d u ij := by
  rw [upperEntryCoordinates_apply, upperEntryCoordinates_apply]
  change (GeneralLinear.Iwasawa.diagonalUnits a⁻¹ * u.val * GeneralLinear.Iwasawa.diagonalUnits a)
    ij.1.1 ij.1.2 = _
  rw [GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply, entryScale]
  simp only [Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

/-- The entry scaling as a real linear equivalence of the coordinate space. -/
def entryScaleEquiv (a : Fin d → ℂˣ) : (UpperEntryPair d → ℂ) ≃L[ℝ] (UpperEntryPair d → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun ij =>
    (LinearEquiv.toContinuousLinearEquiv
      { LinearMap.mulLeft ℝ (entryScale a ij : ℂ) with
        invFun := fun z => ((entryScale a ij)⁻¹ : ℂˣ) * z
        left_inv := fun z => by simp
        right_inv := fun z => by simp })

theorem entryScaleEquiv_apply (a : Fin d → ℂˣ) (x : UpperEntryPair d → ℂ) (ij : UpperEntryPair d) :
    entryScaleEquiv a x ij = (entryScale a ij : ℂ) * x ij := rfl

theorem det_entryScaleEquiv (a : Fin d → ℂˣ) :
    |LinearMap.det ((entryScaleEquiv a : (UpperEntryPair d → ℂ) →L[ℝ] (UpperEntryPair d → ℂ)) :
        (UpperEntryPair d → ℂ) →ₗ[ℝ] (UpperEntryPair d → ℂ))| =
      ∏ ij, ‖(entryScale a ij : ℂ)‖ ^ 2 := by
  have h : ((entryScaleEquiv a : (UpperEntryPair d → ℂ) →L[ℝ] (UpperEntryPair d → ℂ)) :
        (UpperEntryPair d → ℂ) →ₗ[ℝ] (UpperEntryPair d → ℂ)) =
      LinearMap.pi (fun ij => (LinearMap.mulLeft ℝ (entryScale a ij : ℂ)).comp
        (LinearMap.proj ij)) := by
    ext x ij
    rfl
  rw [h, LinearMap.det_pi, Finset.abs_prod]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [NormalizedIntertwining.Archimedean.PositiveIntertwining.abs_det_mulLeft,
    Complex.finrank_real_complex]

theorem conjDiag_eq (a : Fin d → ℂˣ) (x : UpperEntryPair d → ℂ) :
    conjDiag a ((upperEntryCoordinates d).symm x) =
      (upperEntryCoordinates d).symm (entryScaleEquiv a x) := by
  apply (upperEntryCoordinates d).injective
  funext ij
  rw [upperEntryCoordinates_conjDiag, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    entryScaleEquiv_apply]

/-- Change of variables for torus conjugation: `∫ F(t⁻¹ u t) du = ∏_{i<j} |a_i/a_j|_ℂ ∫ F(u) du`
for the entry-product Haar measure, where `|z|_ℂ = |z|²`. -/
theorem integral_conjDiag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : AdditiveHaarMeasure ℂ) (a : Fin d → ℂˣ) (F : upperUnipotent d ℂ → E) :
    ∫ u, F (conjDiag a u) ∂entryHaar ν d =
      (∏ ij : UpperEntryPair d, ‖(entryScale a ij : ℂ)‖ ^ 2)⁻¹ • ∫ u, F u ∂entryHaar ν d := by
  have : ν.measure.IsAddHaarMeasure := ν.isAddHaar
  let e := (upperEntryCoordinates (K := ℂ) d).symm.toMeasurableEquiv
  let L := (entryScaleEquiv a).toHomeomorph.toMeasurableEquiv
  have hL : (upperEntryProductMeasure ν d).map L =
      ENNReal.ofReal |(LinearMap.det ((entryScaleEquiv a : (UpperEntryPair d → ℂ) →L[ℝ]
        (UpperEntryPair d → ℂ)) : (UpperEntryPair d → ℂ) →ₗ[ℝ] (UpperEntryPair d → ℂ)))⁻¹| •
        upperEntryProductMeasure ν d := by
    have hdet : LinearMap.det ((entryScaleEquiv a : (UpperEntryPair d → ℂ) →L[ℝ]
        (UpperEntryPair d → ℂ)) : (UpperEntryPair d → ℂ) →ₗ[ℝ] (UpperEntryPair d → ℂ)) ≠ 0 := by
      rw [← abs_ne_zero, det_entryScaleEquiv]
      exact Finset.prod_ne_zero_iff.mpr fun ij _ => pow_ne_zero _
        (norm_ne_zero_iff.mpr (entryScale a ij).ne_zero)
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet
  unfold entryHaar
  change ∫ u, F (conjDiag a u) ∂(upperEntryProductMeasure ν d).map e =
    _ • ∫ u, F u ∂(upperEntryProductMeasure ν d).map e
  rw [integral_map_equiv, integral_map_equiv]
  have h1 : ∫ x, F (conjDiag a (e x)) ∂upperEntryProductMeasure ν d =
      ∫ x, (F ∘ e) (L x) ∂upperEntryProductMeasure ν d := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg F (conjDiag_eq a x)
  rw [h1, ← integral_map_equiv L (F ∘ e), hL, integral_smul_measure, abs_inv,
    det_entryScaleEquiv, ENNReal.toReal_ofReal (inv_nonneg.mpr (Finset.prod_nonneg
      fun ij _ => sq_nonneg _))]
  rfl

end Langlands.KazhdanPatterson.ComplexExceptional
