import Langlands.Analysis.Local.HaarLine

/-! # Coordinate changes and cancellation for the Haar line

Proof of `Langlands.HaarLine.CoordinatesStatement`: the Haar line and its dual are
one-dimensional, a change of Haar normalization multiplies test coordinates and
distribution coordinates by reciprocal scalars, and the tensor pairing does not depend
on the normalization. -/
noncomputable section
namespace Langlands.HaarLine

open MeasureTheory MeasureTheory.Measure
open scoped NNReal TensorProduct

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem ratio_ne_zero : ratio ν μ ≠ 0 := by
  unfold ratio
  exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure ν μ).ne'

theorem vector_ne_zero : vector μ ≠ 0 := by
  intro h
  have h' := congrArg (coord μ) h
  simp at h'

theorem vector_change : vector ν = ratio ν μ • vector μ := (expand μ (vector ν)).symm

theorem coord_change (x : Mes G) : coord ν x = (ratio ν μ)⁻¹ * coord μ x := by
  apply mul_left_cancel₀ (ratio_ne_zero μ ν)
  rw [mul_inv_cancel_left₀ (ratio_ne_zero μ ν), mul_comm]
  exact (x.property ⟨ν, inferInstance⟩ ⟨μ, inferInstance⟩).symm

theorem dualCoord_change (φ : DualMes G) : dualCoord ν φ = ratio ν μ * dualCoord μ φ := by
  change φ (vector ν) = _
  rw [vector_change μ ν, map_smul]
  rfl

theorem eval_eq (φ : DualMes G) (x : Mes G) : φ x = dualCoord μ φ * coord μ x := by
  rw [mul_comm, ← smul_eq_mul]
  change φ x = coord μ x • φ (vector μ)
  rw [← map_smul, expand]

section Rescale

variable [LocallyCompactSpace G] (c : ℝ≥0) (hc : c ≠ 0)

theorem ratio_smul : letI := IsHaarMeasure.nnreal_smul μ hc
    ratio (c • μ) μ = ((c : ℝ) : ℂ) := by
  simp [ratio, haarScalarFactor_smul]

theorem coord_smul (x : Mes G) : letI := IsHaarMeasure.nnreal_smul μ hc
    coord (c • μ) x = ((c : ℝ) : ℂ)⁻¹ * coord μ x := by
  let := IsHaarMeasure.nnreal_smul μ hc
  rw [coord_change μ (c • μ), ratio_smul μ c hc]

theorem dualCoord_smul (φ : DualMes G) : letI := IsHaarMeasure.nnreal_smul μ hc
    dualCoord (c • μ) φ = ((c : ℝ) : ℂ) * dualCoord μ φ := by
  let := IsHaarMeasure.nnreal_smul μ hc
  rw [dualCoord_change μ (c • μ), ratio_smul μ c hc]

end Rescale

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D : Type w} [AddCommGroup D] [Module ℂ D]

@[simp] theorem testCoord_tmul (f : V) (x : Mes G) :
    testCoord μ V (f ⊗ₜ[ℂ] x) = coord μ x • f := rfl

@[simp] theorem distCoord_tmul (d : D) (φ : DualMes G) :
    distCoord μ D (d ⊗ₜ[ℂ] φ) = dualCoord μ φ • d := rfl

theorem testCoord_change (t : V ⊗[ℂ] Mes G) :
    testCoord ν V t = (ratio ν μ)⁻¹ • testCoord μ V t := by
  induction t using TensorProduct.inductionOn with
  | tmul f x => rw [testCoord_tmul, testCoord_tmul, coord_change μ ν, mul_smul]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, smul_add]

theorem distCoord_change (d : D ⊗[ℂ] DualMes G) :
    distCoord ν D d = ratio ν μ • distCoord μ D d := by
  induction d using TensorProduct.inductionOn with
  | tmul d φ => rw [distCoord_tmul, distCoord_tmul, dualCoord_change μ ν, mul_smul]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, smul_add]

variable (L : D →ₗ[ℂ] Module.Dual ℂ V)

theorem pairing_apply (d : D ⊗[ℂ] DualMes G) (t : V ⊗[ℂ] Mes G) :
    pairing μ L d t = L (distCoord μ D d) (testCoord μ V t) := rfl

theorem pairing_change : pairing ν L = pairing μ L := by
  apply LinearMap.ext
  intro d
  apply LinearMap.ext
  intro t
  rw [pairing_apply, pairing_apply, testCoord_change μ ν, distCoord_change μ ν,
    map_smul L, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (ratio_ne_zero μ ν),
    one_smul]

theorem pairing_tmul (d : D) (φ : DualMes G) (f : V) (x : Mes G) :
    pairing μ L (d ⊗ₜ[ℂ] φ) (f ⊗ₜ[ℂ] x) = φ x * L d f := by
  rw [pairing_apply, distCoord_tmul, testCoord_tmul, map_smul L, LinearMap.smul_apply,
    map_smul, smul_smul, eval_eq μ φ x, smul_eq_mul]

theorem coordinates : CoordinatesStatement.{u,v,w} := by
  intro G _ _ _ _ _ _ μ ν _ _
  refine ⟨(coord μ).finrank_eq.trans (Module.finrank_self ℂ),
    (dualCoord μ).finrank_eq.trans (Module.finrank_self ℂ), vector_ne_zero μ, ratio_self μ,
    ratio_ne_zero μ ν, vector_change μ ν, coord_change μ ν, dualCoord_change μ ν, eval_eq μ, ?_⟩
  intro V _ _ D _ _ L
  exact ⟨testCoord_change μ ν, distCoord_change μ ν, pairing_change μ ν L, pairing_tmul μ L⟩

end Langlands.HaarLine
