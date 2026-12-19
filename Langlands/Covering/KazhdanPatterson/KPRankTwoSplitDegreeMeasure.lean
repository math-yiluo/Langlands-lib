import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitIdeleTorus
import Langlands.Analysis.Local.QuotientMass
import Langlands.Global.LeftCosetSpace

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped NNReal ENNReal Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration

variable (F : Type) [Field F] [NumberField F]
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π₀" => leftQuotientMap Λ

/-- The logarithm of the first idèle norm on rational diagonal classes. -/
def diagonalQuotientDegree : Q → ℝ :=
  descend Λ (diagonalDegree F) (fun a x => by
    rw [diagonalDegree_mul, diagonalDegree_rational F a.property, zero_add])
local notation "d" => diagonalQuotientDegree F

theorem diagonalQuotientDegree_mk (x : Z) : d (π₀ x) = diagonalDegree F x := rfl

theorem continuous_diagonalQuotientDegree : Continuous (d) :=
  (LeftCosetSpace.continuous_iff Λ).mpr (continuous_diagonalDegree F)

theorem diagonalQuotientDegree_surjective : Function.Surjective (d) :=
  fun t => ⟨π₀ (diagonalFlow F t), diagonalDegree_flow F t⟩

theorem diagonalQuotientDegree_translate (t : ℝ) (q : Q) :
    d (rightTranslate Λ (diagonalFlow F t) q) = t + d q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  change diagonalDegree F (x * diagonalFlow F t) = t + diagonalDegree F x
  rw [diagonalDegree_mul, diagonalDegree_flow, add_comm]

/-- The inverse image of a compact range of logarithmic norms is compact modulo
rational diagonal multiplication. -/
theorem isCompact_diagonalQuotientDegree_preimage {S : Set ℝ} (hS : IsCompact S) :
    IsCompact ((d) ⁻¹' S) := by
  obtain ⟨B,hB,hB₀,h⟩ := exists_compact_diagonal_reduction F
  have he : (d) ⁻¹' S = (π₀) '' (((diagonalFlow F) '' S) * B) := by
    ext q
    constructor
    · obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      intro hx
      obtain ⟨a,ha,y,hy,hxy⟩ := h x
      refine ⟨a * x, hxy.symm ▸ mul_mem_mul (mem_image_of_mem (diagonalFlow F) hx) hy, ?_⟩
      exact LeftCosetSpace.mk_subgroup_mul Λ ⟨a,ha⟩ x
    · rintro ⟨_,⟨_,⟨t,ht,rfl⟩,y,hy,rfl⟩,rfl⟩
      rw [mem_preimage, diagonalQuotientDegree_mk, diagonalDegree_mul, diagonalDegree_flow,
        hB₀ y hy, add_zero]
      exact ht
  rw [he]
  exact ((hS.image (continuous_diagonalFlow F)).mul hB).image
    (leftQuotient_isOpenQuotientMap Λ).continuous

variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]

/-- The mass per unit of the first logarithmic norm. -/
def splitDegreeFactor (ν : Measure (Q)) : ℝ≥0 := ((ν.map (d)) (Ioc 0 1)).toNNReal

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]

theorem isAddHaarMeasure_diagonalQuotientDegree {μ : Measure (Z)} {ν : Measure (Q)}
    (hν : IsCompatible Λ μ Measure.count ν) : (ν.map (d)).IsAddHaarMeasure := by
  have hd := (continuous_diagonalQuotientDegree F).measurable
  have := hν.regular
  have := hν.isOpenPosMeasure
  refine { lt_top_of_isCompact := ?_, map_add_left_eq_self := ?_,
           open_pos := ((continuous_diagonalQuotientDegree F).isOpenPosMeasure_map
             (diagonalQuotientDegree_surjective F) (μ := ν)).open_pos }
  · intro S hS
    rw [Measure.map_apply hd hS.measurableSet]
    exact (isCompact_diagonalQuotientDegree_preimage F hS).measure_lt_top
  · intro t
    rw [Measure.map_map (measurable_const_add t) hd]
    have he : (t + ·) ∘ (d) = (d) ∘ rightTranslate Λ (diagonalFlow F t) :=
      funext fun q => (diagonalQuotientDegree_translate F t q).symm
    have hp := hν.right_invariant (diagonalFlow F t)
    rw [he, ← Measure.map_map hd hp.measurable, hp.map_eq]

omit [BorelSpace (Q)] [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)] in
private theorem splitDegreeFactor_eq (ν : Measure (Q)) [(ν.map (d)).IsAddHaarMeasure] :
    splitDegreeFactor F ν = Measure.addHaarScalarFactor (ν.map (d)) volume := by
  unfold splitDegreeFactor
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (ν.map (d)) volume]
  simp [Measure.smul_apply, Real.volume_Ioc]

theorem splitDegreeFactor_pos {μ : Measure (Z)} {ν : Measure (Q)}
    (hν : IsCompatible Λ μ Measure.count ν) : 0 < splitDegreeFactor F ν := by
  have := isAddHaarMeasure_diagonalQuotientDegree F hν
  rw [splitDegreeFactor_eq]
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

/-- The entire compact transverse mass is absorbed in a single positive factor. -/
theorem map_diagonalQuotientDegree {μ : Measure (Z)} {ν : Measure (Q)}
    (hν : IsCompatible Λ μ Measure.count ν) :
    ν.map (d) = splitDegreeFactor F ν • volume := by
  have := isAddHaarMeasure_diagonalQuotientDegree F hν
  rw [splitDegreeFactor_eq]
  exact Measure.isAddLeftInvariant_eq_smul _ _

theorem integral_diagonalQuotientDegree {μ : Measure (Z)} {ν : Measure (Q)}
    (hν : IsCompatible Λ μ Measure.count ν) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun q => f (d q)) ν ∧
    (∫ q, f (d q) ∂ν) = (splitDegreeFactor F ν : ℂ) * ∫ t, f t := by
  have hi : Integrable f (ν.map (d)) := by
    rw [map_diagonalQuotientDegree F hν]
    exact hf.smul_measure (by simp)
  have hd := (continuous_diagonalQuotientDegree F).measurable
  refine ⟨hi.comp_measurable hd, ?_⟩
  rw [← integral_map hd.aemeasurable hi.aestronglyMeasurable, map_diagonalQuotientDegree F hν,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
