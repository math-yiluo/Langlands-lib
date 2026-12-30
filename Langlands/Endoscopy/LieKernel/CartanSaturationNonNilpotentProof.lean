import Langlands.Endoscopy.LieKernel.CartanSaturationTransport
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual

/-! # Descent at points with nonnilpotent adjoint -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open LieAlgebra Weighted Langlands.Algebra Filter MeasureTheory Set CartanSaturation.Descent
open scoped _root_.Topology NNReal ENNReal

universe u v

private theorem translate_volume {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {H : LieSubalgebra F L} [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H] (σ : Measure H) [σ.IsAddHaarMeasure]
    (z : H) (V : Set H) (A : Set L) :
    σ {w ∈ V | (z : L) + w.val ∈ A} = σ {w ∈ (Homeomorph.addLeft z) '' V | w.val ∈ A} := by
  rw [← measure_preimage_add σ z {w ∈ (Homeomorph.addLeft z) '' V | w.val ∈ A}]
  congr 1
  ext w
  change _ ↔ z + w ∈ (Homeomorph.addLeft z) '' V ∧ (z : L) + w.val ∈ A
  rw [show z + w ∈ (Homeomorph.addLeft z) '' V ↔ w ∈ V from
    (Homeomorph.addLeft z).injective.mem_set_image]
  rfl

set_option maxHeartbeats 1400000 in
/-- The semisimple part has a proper centralizer. Apply the smaller-dimensional
bound there and use the transverse volume formula to return to the ambient algebra. -/
theorem nonNilpotent : NonNilpotentStatement.{u,v} := by
  intro chart F _ _ _ _ _ L _ _ _ _ _ _ _ _ ih T hT μ _ ν _ z hn
  have : HasCentralRadical F L :=
    hasCentralRadical_of_radical_le F L (by rw [radical_eq_bot]; exact bot_le)
  have : IsKilling F (L ⧸ center F L) :=
    isKilling_centerQuotient ((hasCentralRadical_iff F L).mp inferInstance)
  let s : L := adjointJordanSemisimpleElement (K := F) z
  have hs : (ad F L s).IsSemisimple := isSemisimple_ad_adjointJordanSemisimpleElement z
  have hs0 : ad F L s ≠ 0 := mt (ad_adjointJordanSemisimpleElement_eq_zero_iff z).mp hn
  let H := adjointCentralizer (K := F) s
  let W := H.toSubmodule
  let z' : H := adjointJordanCentralizerPoint (K := F) z
  have hz : IsUnit (adjointCentralizerTransverseAction s z') :=
    isUnit_adjointCentralizerTransverseAction_jordan z
  have hdim : Module.finrank F H < Module.finrank F L := finrank_adjointCentralizer_lt hs0
  have : HasCentralRadical F H := hasCentralRadical_adjointCentralizer hs
  let _ : TopologicalSpace H := inferInstanceAs (TopologicalSpace W)
  let _ : MeasurableSpace H := inferInstanceAs (MeasurableSpace W)
  have : IsModuleTopology F H := inferInstanceAs (IsModuleTopology F W)
  have : BorelSpace H := inferInstanceAs (BorelSpace W)
  have := HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F H
  have := HarmonicAnalysis.t2Space_of_finiteDimensional F H
  have := IsModuleTopology.isTopologicalAddGroup F H
  let σ : Measure H := Measure.addHaar
  obtain ⟨d, hd, hdisc⟩ := transverse_factor hs z' hz
  let E := Homeomorph.addLeft z'
  have he : Tendsto E (𝓝 0) (𝓝 z') := by
    have he0 : E 0 = z' := add_zero z'
    simpa only [he0] using E.continuous.tendsto 0
  obtain ⟨V, hVc, hVo, hV0, hVU, c, _, hbox⟩ := (chart T).2 μ z (ad F L s).range W
    (range_le z' hz) (isCompl_adjointCentralizer_range hs).symm σ _ (he.eventually hdisc)
  obtain ⟨K, _, _, hK, hvol⟩ := hbox V (Subset.refl V) hVc
  let U := E '' V
  have hu : ∀ w ∈ U, (∀ x : L, ⁅(w : L), x⁆ = 0 → x ∈ H) ∧
      lieDiscriminantFactor F (w : L) = lieDiscriminantFactor F w * d := by
    rintro _ ⟨w, hw, rfl⟩
    exact hVU hw
  obtain ⟨C, hC⟩ := slice_bound hT ν σ (E.isOpenMap V hVo) hd hu (restrict_equiv (s := s))
    (fun S hS τ _ => ih hdim S hS σ τ U (hVc.image E.continuous))
  refine ⟨K, hK (hVo.mem_nhds hV0), c * C, fun B δ hB => ?_⟩
  rw [hvol B δ hB, ENNReal.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (C : ℝ≥0∞)]
  have ht := translate_volume σ z' V (sat F (T.subtype '' B))
  exact mul_le_mul_right (ht.le.trans (hC B δ hB)) _

end Langlands.Endoscopy.LieKernel.CartanSaturation
