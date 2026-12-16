import Langlands.Endoscopy.Weighted.ArthurWeight

/-! # Transport of Arthur's relative weight -/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory
open scoped Pointwise

universe u v w

/-- A common translation preserves the weight. Dilation and the change of Haar
measure contribute the factors `r ^ Module.finrank ℝ V` and `c`, respectively. -/
theorem weightTransport : WeightTransportStatement.{u,v,w} := by
  intro I _ V _ _ _ _ _ W _ _ _ _ _ μ _ ν _ e c _ hν r hr t y
  have hvertices : Set.range (fun i => t + r • e (y i)) =
      t +ᵥ (e '' (r • Set.range y)) := by
    change _ = (t + ·) '' (e '' ((r • ·) '' Set.range y))
    rw [Set.image_image, Set.image_image, ← Set.range_comp']
    simp only [map_smul]
  have himage (s : Set V) : convexHull ℝ (e '' s) = e '' convexHull ℝ s :=
    (e.toLinearMap.image_convexHull s).symm
  have hmeasure (s : Set V) : ν (t +ᵥ (e '' s)) = c • μ s := by
    have he : MeasurableEmbedding e :=
      e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [measure_vadd, hν, Measure.smul_apply, he.map_apply,
      Set.preimage_image_eq _ e.injective]
  unfold arthurWeight Measure.real
  rw [hvertices, convexHull_vadd, himage, convexHull_smul]
  rw [hmeasure, μ.addHaar_smul_of_nonneg hr.le]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_assoc]

end Langlands.Endoscopy.Weighted
