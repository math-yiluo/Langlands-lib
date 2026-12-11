import Langlands.Analysis.BilinFormLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Boundary integration on coordinate chambers -/

noncomputable section

open Filter Module MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {m : ℕ}

private def coordinateChamberMarginal (S : Finset (Fin m)) (i : Fin m) : Measure ℝ :=
  if i ∈ S then volume.restrict (Ioi 0) else volume

private instance (S : Finset (Fin m)) (i : Fin m) :
    IsLocallyFiniteMeasure (coordinateChamberMarginal S i) := by
  unfold coordinateChamberMarginal
  split <;> infer_instance

/-- Lebesgue measure on the chamber with the listed coordinates positive
and all other coordinates unrestricted. -/
def coordinateChamberMeasure (S : Finset (Fin m)) : Measure (Fin m → ℝ) :=
  Measure.pi (coordinateChamberMarginal S)

theorem coordinateChamberMeasure_eq_restrict (S : Finset (Fin m)) :
    coordinateChamberMeasure S = volume.restrict {x | ∀ i ∈ S, 0 < x i} := by
  let U (i : Fin m) : Set ℝ := if i ∈ S then Ioi 0 else univ
  have hU : (univ.pi U : Set (Fin m → ℝ)) = {x | ∀ i ∈ S, 0 < x i} := by
    ext x
    simp only [Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq, U]
    constructor
    · intro h i hi
      simpa [hi] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa [hi] using h i hi
      · simp [hi]
  rw [← hU, volume_pi, Measure.restrict_pi_pi, coordinateChamberMeasure]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi, coordinateChamberMarginal]

instance (S : Finset (Fin m)) : IsLocallyFiniteMeasure (coordinateChamberMeasure S) :=
  Measure.pi.isLocallyFiniteMeasure

variable {n : ℕ}

/-- In coordinates on the wall where coordinate `i` is zero, the chamber
wall measure restricts the other coordinates by their chamber inequalities. -/
def coordinateChamberWallMeasure (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun j ↦ coordinateChamberMarginal S (i.succAbove j)

theorem coordinateChamberWallMeasure_eq_restrict (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    coordinateChamberWallMeasure S i =
      volume.restrict {y | ∀ j, i.succAbove j ∈ S → 0 < (y : Fin n → ℝ) j} := by
  let S' := Finset.univ.filter (fun j ↦ i.succAbove j ∈ S)
  have h : coordinateChamberWallMeasure S i = coordinateChamberMeasure S' := by
    unfold coordinateChamberWallMeasure coordinateChamberMeasure
    congr 1
    ext j : 2
    simp [coordinateChamberMarginal, S']
  rw [h, coordinateChamberMeasure_eq_restrict]
  simp [S']

instance (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    IsLocallyFiniteMeasure (coordinateChamberWallMeasure S i) :=
  Measure.pi.isLocallyFiniteMeasure

private theorem insertNth_eq_affine (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    i.insertNth t y = t • Pi.single i (1 : ℝ) + i.insertNth 0 y := by
  funext j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simp
  · simp

private theorem hasCompactSupport_insertNth {F : (Fin (n + 1) → ℝ) → ℂ}
    (hF : HasCompactSupport F) (i : Fin (n + 1)) (y : Fin n → ℝ) :
    HasCompactSupport (fun t ↦ F (i.insertNth t y)) := by
  have hK := hF.image (continuous_apply i)
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun t ht ↦ ?_) hK.isClosed)
  exact ⟨i.insertNth t y, subset_tsupport _ ht, by simp⟩

private theorem integral_coordinateChamberMarginal_deriv (S : Finset (Fin m)) (i : Fin m)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    (∫ t, deriv f t ∂coordinateChamberMarginal S i) = if i ∈ S then - f 0 else 0 := by
  by_cases hi : i ∈ S
  · simpa [coordinateChamberMarginal, hi] using hfs.integral_Ioi_deriv_eq hf 0
  · simp only [coordinateChamberMarginal, ite_eq_right hi]
    have hdi : Integrable (deriv f) (volume : Measure ℝ) :=
      (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hfs.deriv
    rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hdi, compl_Ioi,
      hfs.integral_Ioi_deriv_eq hf, hfs.integral_Iic_deriv_eq hf, neg_add_cancel]

/-- Integrating one coordinate derivative gives minus the trace on that
wall for a positive coordinate, and gives zero for an unrestricted
coordinate. -/
theorem integral_coordinateChamberMeasure_fderiv (S : Finset (Fin (n + 1))) (i : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F) :
    (∫ x, fderiv ℝ F x (Pi.single i (1 : ℝ)) ∂coordinateChamberMeasure S) =
      if i ∈ S then - ∫ y, F (i.insertNth 0 y) ∂coordinateChamberWallMeasure S i else 0 := by
  let μ := coordinateChamberMarginal S
  let ν := coordinateChamberWallMeasure S i
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have he : MeasurePreserving e ((μ i).prod ν) (coordinateChamberMeasure S) :=
    (measurePreserving_piFinSuccAbove μ i).symm
  let v : Fin (n + 1) → ℝ := Pi.single i 1
  let D := fun x ↦ fderiv ℝ F x v
  have hD : Integrable D (coordinateChamberMeasure S) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFs.fderiv_apply ℝ v)
  change (∫ x, D x ∂coordinateChamberMeasure S) = _
  rw [← he.integral_comp']
  change (∫ x, (D ∘ e) x ∂(μ i).prod ν) = _
  rw [integral_prod_symm _ (he.integrable_comp_of_integrable hD)]
  have hs (y : Fin n → ℝ) :
      (∫ t, D (e (t, y)) ∂μ i) = if i ∈ S then - F (i.insertNth 0 y) else 0 := by
    let f := fun t ↦ F (i.insertNth t y)
    have hline : (fun t : ℝ ↦ i.insertNth t y) = fun t ↦ t • v + i.insertNth 0 y :=
      funext (insertNth_eq_affine i y)
    have hf : ContDiff ℝ 1 f := by
      change ContDiff ℝ 1 (F ∘ fun t ↦ i.insertNth t y)
      rw [hline]
      exact hF.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
    have hd (t : ℝ) : HasDerivAt (fun r : ℝ ↦ i.insertNth r y) v t := by
      rw [hline]
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const v).add_const (i.insertNth 0 y)
    have hdf (t : ℝ) : deriv f t = D (e (t, y)) :=
      ((hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
    simp_rw [← hdf]
    exact integral_coordinateChamberMarginal_deriv S i hf (hasCompactSupport_insertNth hFs i y)
  change (∫ y, ∫ t, D (e (t, y)) ∂μ i ∂ν) = _
  simp_rw [hs]
  by_cases hi : i ∈ S <;> simp [hi, ν, integral_neg]

section Green

local notation "E" => Fin (n + 1) → ℝ
local notation "b" => Pi.basisFun ℝ (Fin (n + 1))

variable (B : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ)) (hB : B.Nondegenerate)

include B hB in
/-- The bilinear Green boundary expression in the direction dual to the
coordinate covector for the given wall. -/
def coordinateChamberGreenFlux (F G : E → ℂ) (i : Fin (n + 1)) (x : E) : ℂ :=
  let d := B.dualBasis hB b i
  F x * fderiv ℝ G x d - G x * fderiv ℝ F x d

private theorem contDiff_coordinateChamberGreenFlux {F G : E → ℂ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (i : Fin (n + 1)) :
    ContDiff ℝ 1 (coordinateChamberGreenFlux B hB F G i) := by
  have hF' := (hF.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiff_const (c := B.dualBasis hB b i))
  have hG' := (hG.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiff_const (c := B.dualBasis hB b i))
  exact ((hF.of_le (by norm_num)).mul hG').sub ((hG.of_le (by norm_num)).mul hF')

private theorem hasCompactSupport_coordinateChamberGreenFlux {F G : E → ℂ}
    (hG : HasCompactSupport G) (i : Fin (n + 1)) :
    HasCompactSupport (coordinateChamberGreenFlux B hB F G i) :=
  (hG.fderiv_apply ℝ _).mul_left.sub hG.mul_right

theorem integrable_coordinateChamberGreenFlux_wall (S : Finset (Fin (n + 1)))
    {F G : E → ℂ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hGs : HasCompactSupport G) (i : Fin (n + 1)) :
    Integrable (fun y ↦ coordinateChamberGreenFlux B hB F G i (i.insertNth 0 y))
      (coordinateChamberWallMeasure S i) := by
  let J := coordinateChamberGreenFlux B hB F G i
  have hJ := contDiff_coordinateChamberGreenFlux B hB hF hG i
  have hJs := hasCompactSupport_coordinateChamberGreenFlux B hB (F := F) hGs i
  apply (hJ.continuous.comp (continuous_const.finInsertNth i continuous_id)).integrable_of_hasCompactSupport
  have hK := hJs.image (continuous_pi fun j : Fin n ↦ continuous_apply (i.succAbove j))
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_) hK.isClosed)
  exact ⟨i.insertNth 0 y, subset_tsupport J hy, by ext j; simp⟩

private theorem sum_mul_dualBasis_comm (hSymm : B.IsSymm) (A C : E →L[ℝ] ℂ) :
    let d := B.dualBasis hB b
    (∑ i, A (b i) * C (d i)) = ∑ i, C (b i) * A (d i) := by
  intro d
  have hcoef (i j : Fin (n + 1)) : (b).repr (d i) j = (b).repr (d j) i :=
    (bilinForm_dualBasis_apply_eq_repr B hB b j (d i)).symm.trans
      ((hSymm.eq (d j) (d i)).trans (bilinForm_dualBasis_apply_eq_repr B hB b i (d j)))
  have hD (T : E →L[ℝ] ℂ) (i : Fin (n + 1)) :
      T (d i) = ∑ j, (b).repr (d i) j • T (b j) := by
    conv_lhs => rw [← (b).sum_repr (d i)]
    simp only [map_sum, map_smul]
  simp_rw [hD, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ A (b i) * ((b).repr (d i) j • C (b j)))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoef j i, Complex.real_smul, Complex.real_smul]
  ring

private theorem bilinFormLaplacian_eq_sum_coordinateConormal {F : E → ℂ}
    (hF : ContDiff ℝ 2 F) (x : E) :
    bilinFormLaplacian B hB b F x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ F y (B.dualBasis hB b i)) x (b i) := by
  simp only [bilinFormLaplacian, iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eval := ContinuousLinearMap.apply ℝ ℂ (B.dualBasis hB b i)
  have h := ((hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  change _ = fderiv ℝ (eval ∘ fderiv ℝ F) x (b i)
  rw [(eval.hasFDerivAt.comp x h).fderiv, ContinuousLinearMap.comp_apply]
  exact hF.contDiffAt.isSymmSndFDerivAt (by simp) (B.dualBasis hB b i) (b i)

private theorem green_eq_sum_coordinateDerivatives (hSymm : B.IsSymm) {F G : E → ℂ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : E) :
    F x * bilinFormLaplacian B hB b G x - G x * bilinFormLaplacian B hB b F x =
      ∑ i, fderiv ℝ (coordinateChamberGreenFlux B hB F G i) x (b i) := by
  let d := B.dualBasis hB b
  let J (U : E → ℂ) (i : Fin (n + 1)) := fun y ↦ fderiv ℝ U y (d i)
  have hF₁ := hF.differentiable (by norm_num) x
  have hG₁ := hG.differentiable (by norm_num) x
  have hF₂ (i : Fin (n + 1)) : DifferentiableAt ℝ (J F i) x :=
    ((hF.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiff_const (c := d i))).differentiable one_ne_zero x
  have hG₂ (i : Fin (n + 1)) : DifferentiableAt ℝ (J G i) x :=
    ((hG.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiff_const (c := d i))).differentiable one_ne_zero x
  have hj (i : Fin (n + 1)) :
      fderiv ℝ (coordinateChamberGreenFlux B hB F G i) x (b i) =
        (F x * fderiv ℝ (J G i) x (b i) - G x * fderiv ℝ (J F i) x (b i)) +
          (fderiv ℝ F x (b i) * J G i x - fderiv ℝ G x (b i) * J F i x) := by
    change fderiv ℝ ((F * J G i) - (G * J F i)) x (b i) = _
    rw [fderiv_sub (hF₁.mul (hG₂ i)) (hG₁.mul (hF₂ i)),
      fderiv_mul hF₁ (hG₂ i), fderiv_mul hG₁ (hF₂ i)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [bilinFormLaplacian_eq_sum_coordinateConormal B hB hG,
    bilinFormLaplacian_eq_sum_coordinateConormal B hB hF,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [hj, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc := sum_mul_dualBasis_comm B hB hSymm (fderiv ℝ F x) (fderiv ℝ G x)
  change (∑ i, fderiv ℝ F x (b i) * J G i x) =
    ∑ i, fderiv ℝ G x (b i) * J F i x at hc
  rw [hc, sub_self, add_zero]

/-- Green's formula for the constant quadratic operator of a symmetric
form on a coordinate chamber. Only the constrained coordinates
contribute wall integrals. -/
theorem integral_coordinateChamberMeasure_green (S : Finset (Fin (n + 1)))
    (hSymm : B.IsSymm) {F G : E → ℂ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hGs : HasCompactSupport G) :
    (∫ x, (F x * bilinFormLaplacian B hB b G x - G x * bilinFormLaplacian B hB b F x)
      ∂coordinateChamberMeasure S) =
      ∑ i ∈ S, -(∫ y, coordinateChamberGreenFlux B hB F G i (i.insertNth 0 y)
        ∂coordinateChamberWallMeasure S i) := by
  let J := coordinateChamberGreenFlux B hB F G
  have hJ (i : Fin (n + 1)) := contDiff_coordinateChamberGreenFlux B hB hF hG i
  have hJs (i : Fin (n + 1)) := hasCompactSupport_coordinateChamberGreenFlux B hB (F := F) hGs i
  have hInt (i : Fin (n + 1)) :
      Integrable (fun x ↦ fderiv ℝ (J i) x (b i)) (coordinateChamberMeasure S) :=
    (((hJ i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hJs i).fderiv_apply ℝ (b i))
  simp_rw [green_eq_sum_coordinateDerivatives B hB hSymm hF hG]
  rw [integral_finsetSum _ (fun i _ ↦ hInt i)]
  have hEq (i : Fin (n + 1)) :
      (∫ x, fderiv ℝ (J i) x (b i) ∂coordinateChamberMeasure S) =
        if i ∈ S then -(∫ y, J i (i.insertNth 0 y) ∂coordinateChamberWallMeasure S i) else 0 := by
    simpa only [Pi.basisFun_apply] using
      integral_coordinateChamberMeasure_fderiv S i (hJ i) (hJs i)
  simp_rw [hEq]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end Green

end Langlands.Analysis
