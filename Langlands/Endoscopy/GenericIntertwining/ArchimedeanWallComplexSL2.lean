import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRootModulus

/-! # Opposite planar charts from a complex rank-one homomorphism -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence
open Langlands.Archimedean.ComplexUnitary ComplexKernel
open _root_.MeasureTheory
open scoped Matrix ComplexConjugate

universe u v

namespace ComplexKernel

/-- Inclusion of the compact matrix group into the complex root group. -/
def inclusion : SU →ₜ* SL2.G ℂ where
  toFun k := ⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem inclusion_unitary (k : SU) : (inclusion k).valᴴ * (inclusion k).val = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1

private theorem scale (z : ℂ) : (splitScale ℂ (logRadius z) : ℂ) = chartRadius z := by
  change (Real.exp (logRadius z) : ℂ) = _
  rw [logRadius, ← chartRadius_sq, Real.log_pow]
  norm_num [Real.exp_log (chartRadius_pos z)]

private theorem scale_neg (z : ℂ) : (splitScale ℂ (-logRadius z) : ℂ) = (chartRadius z : ℂ)⁻¹ := by
  change (Real.exp (-logRadius z) : ℂ) = _
  rw [Real.exp_neg, Complex.ofReal_inv, ← scale]
  rfl

private theorem radius_sq (z : ℂ) : (chartRadius z : ℂ)^2 = 1 + z * conj z := by
  rw [← Complex.ofReal_pow, chartRadius_sq, chartNormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
theorem lower_inverse (z : ℂ) : (sl2Lower (conj z))⁻¹ =
    inclusion (chart z) * sl2Diag (splitScale ℂ (logRadius z)) *
      sl2Upper (-z / (chartRadius z : ℂ)^2) := by
  have hr : (chartRadius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne'
  have hv : (inclusion (chart z)).val = (chart z).val := rfl
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, hv, chart_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Lower, sl2Upper, sl2Diag, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, scale] <;> field_simp <;> ring_nf
  all_goals linear_combination radius_sq z

set_option maxHeartbeats 800000 in
theorem upper_inverse (z : ℂ) : (sl2Upper (-z))⁻¹ =
    inclusion (chart z) * sl2Diag (splitScale ℂ (-logRadius z)) *
      sl2Lower (conj z / (chartRadius z : ℂ)^2) := by
  have hr : (chartRadius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne'
  have hv : (inclusion (chart z)).val = (chart z).val := rfl
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, hv, chart_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Lower, sl2Upper, sl2Diag, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, scale_neg] <;> field_simp <;> ring_nf
  all_goals linear_combination radius_sq z

theorem map_conj : LocalFactor.ComplexTate.measure.map Complex.conjLIE =
    LocalFactor.ComplexTate.measure := by
  rw [LocalFactor.ComplexTate.measure, Measure.map_smul, Complex.conjLIE.measurePreserving.map_eq]
  exact Complex.conjLIE.continuous.aemeasurable

end ComplexKernel

namespace RootMap

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {ι : SL2.G ℂ →ₜ* G} (h : RootMap w H ι)

def compactMap : SU →ₜ* R.maximalCompact where
  toFun k := ⟨ι (inclusion k), h.compact _ (inclusion_unitary k)⟩
  map_one' := Subtype.ext (by change ι (inclusion 1) = 1; rw [map_one, map_one])
  map_mul' k l := Subtype.ext (by
    change ι (inclusion (k * l)) = ι (inclusion k) * ι (inclusion l)
    rw [map_mul, map_mul])
  continuous_toFun := (ι.continuous.comp inclusion.continuous).subtype_mk _

def complexSource [MeasurableSpace w.domain] [BorelSpace w.domain] (hρ : P.rho H = 2) :
    PlanarChart w (LocalFactor.ComplexTate.measure.map h.forward) h.compactMap H where
  coord := h.forward ∘ Complex.conjLIE
  measurable := h.continuous_forward.measurable.comp Complex.conjLIE.continuous.measurable
  volume_eq := by
    rw [← Measure.map_map h.continuous_forward.measurable Complex.conjLIE.continuous.measurable,
      ComplexKernel.map_conj]
  rho := hρ
  factor z := by
    refine ⟨h.lowerRoot (conj z), h.upperRoot (-z / (chartRadius z : ℂ)^2), rfl, ?_⟩
    change (ι (sl2Lower (conj z)))⁻¹ * w.rep = ι (inclusion (chart z)) * _ * ι (sl2Upper _)
    rw [h.rep, mul_one, ← map_inv, ComplexKernel.lower_inverse, map_mul, map_mul, h.cover]

def complexTarget [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    (hρ : Q.rho (-w.split.symm H) = 2) :
    PlanarChart w.inverseLift (LocalFactor.ComplexTate.measure.map h.backward)
      h.compactMap (-w.split.symm H) where
  coord := h.backward
  measurable := h.continuous_backward.measurable
  volume_eq := rfl
  rho := hρ
  factor z := by
    refine ⟨h.upperRoot (-z), h.lowerRoot (conj z / (chartRadius z : ℂ)^2), rfl, ?_⟩
    change (ι (sl2Upper (-z)))⁻¹ * w.rep⁻¹ = ι (inclusion (chart z)) * _ * ι (sl2Lower _)
    rw [h.rep, inv_one, mul_one, ← map_inv, ComplexKernel.upper_inverse, map_mul, map_mul,
      h.cover_opposite]

end RootMap
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
