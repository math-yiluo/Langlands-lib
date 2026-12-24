import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Haar measures for the elliptic root cover and the auxiliary quotient -/

noncomputable section

open MeasureTheory Topology TopologicalSpace

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  (d : F) [Fact (¬ IsSquare d)]

/-- The auxiliary torus modulo the scalar subgroup. -/
abbrev auxiliaryQuotient := (Extension d)ˣ ⧸ (hilbertMap d).ker

omit [ProperSpace F] [Fact (¬ IsSquare d)] in
theorem hilbertMap_ker : (hilbertMap d).ker = (scalarUnits d).range := by
  ext x
  exact hilbertMap_eq_one_iff x

/-- Hilbert 90 with the quotient and torus topologies. -/
def hilbertQuotient : auxiliaryQuotient d ≃ₜ* Torus d where
  toMulEquiv := QuotientGroup.quotientKerEquivOfSurjective (hilbertMap d) hilbertMap_surjective
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk (hilbertMap d).ker).continuous_iff]
    exact hilbertMap_continuous d
  continuous_invFun := by
    let e := QuotientGroup.quotientKerEquivOfSurjective (hilbertMap d) hilbertMap_surjective
    rw [(hilbertMap_isQuotientMap d).continuous_iff]
    change Continuous (e.symm ∘ hilbertMap d)
    apply QuotientGroup.continuous_mk.congr
    intro y
    exact (e.symm_apply_apply (QuotientGroup.mk y)).symm

@[simp]
theorem hilbertQuotient_mk (y : (Extension d)ˣ) :
    hilbertQuotient d (QuotientGroup.mk y) = hilbertMap d y := rfl

variable {d} [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))

section Auxiliary

variable [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)]

/-- Transport the chosen Haar measure to the quotient by scalars. -/
def auxiliaryQuotientMeasure : Measure (auxiliaryQuotient d) := dt.map (hilbertQuotient d).symm

theorem auxiliaryQuotientMeasure_isHaarMeasure [dt.IsHaarMeasure] :
    (auxiliaryQuotientMeasure dt).IsHaarMeasure :=
  (hilbertQuotient d).symm.isHaarMeasure_map dt

theorem measurePreserving_hilbertQuotient :
    MeasurePreserving (hilbertQuotient d) (auxiliaryQuotientMeasure dt) dt := by
  refine ⟨(hilbertQuotient d).continuous.measurable, ?_⟩
  exact (hilbertQuotient d).toHomeomorph.toMeasurableEquiv.map_map_symm

theorem integral_hilbertQuotient (g : Torus d → ℂ) :
    ∫ q, g (hilbertQuotient d q) ∂auxiliaryQuotientMeasure dt = ∫ z, g z ∂dt :=
  (measurePreserving_hilbertQuotient dt).integral_comp
    (hilbertQuotient d).toHomeomorph.toMeasurableEquiv.measurableEmbedding g

end Auxiliary

section Cover

variable [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)] (hl : LocalClasses d)

private local instance : MeasurableSingletonClass ℤˣ where
  measurableSet_singleton z := by
    refine ⟨{(z : ℤ)}, measurableSet_singleton _, ?_⟩
    ext w
    exact Units.ext_iff.symm

/-- Haar probability on the group of signs. -/
def signProbability : Measure ℤˣ := Measure.haarMeasure ⊤

theorem signProbability_isProbabilityMeasure : IsProbabilityMeasure signProbability :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts ℤˣ))⟩

attribute [local instance] signProbability_isProbabilityMeasure

theorem integral_signProbability (f : ℤˣ → ℂ) :
    ∫ a, f a ∂signProbability = (f 1 + f (-1)) / 2 := by
  have : signProbability.IsHaarMeasure := by unfold signProbability; infer_instance
  have hi (g : ℤˣ → ℂ) : Integrable g signProbability :=
    (show Continuous g from continuous_of_discreteTopology).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun a : ℤˣ => f a + f (-1 * a)) = fun _ => f 1 + f (-1) := by
    funext a
    rcases Int.units_eq_one_or a with rfl | rfl <;> simp [add_comm]
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_two]
  nth_rw 2 [← integral_mul_left_eq_self f (-1 : ℤˣ)]
  rw [← integral_add (hi _) (hi _), he, integral_const]
  simp

/-- The lift of the chosen Haar measure using probability on each two-point fiber. -/
def rootCoverMeasure : Measure (rootCover d) :=
  (dt.prod signProbability).map (rootSplit hl).symm

theorem rootCoverMeasure_isHaarMeasure [dt.IsHaarMeasure] :
    (rootCoverMeasure dt hl).IsHaarMeasure := by
  have : signProbability.IsHaarMeasure := by unfold signProbability; infer_instance
  exact (rootSplit hl).symm.isHaarMeasure_map _ (rootSplit_symm_continuous hl)
    (rootSplitHomeomorph hl).continuous

theorem measurePreserving_rootProjection :
    MeasurePreserving (rootProjection d) (rootCoverMeasure dt hl) dt := by
  refine ⟨(rootProjection_continuous d).measurable, ?_⟩
  rw [rootCoverMeasure, Measure.map_map (rootProjection_continuous d).measurable
    (rootSplit_symm_continuous hl).measurable]
  have he : rootProjection d ∘ (rootSplit hl).symm = Prod.fst := by
    funext x
    rw [Function.comp_apply, ← rootSplit_fst hl, MulEquiv.apply_symm_apply]
  rw [he, Measure.map_fst_prod, measure_univ, one_smul]

theorem integral_rootProjection {g : Torus d → ℂ} (hg : Continuous g) :
    ∫ p, g (rootProjection d p) ∂rootCoverMeasure dt hl = ∫ z, g z ∂dt := by
  have h := measurePreserving_rootProjection dt hl
  exact (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (congrArg (fun ν => ∫ z, g z ∂ν) h.map_eq)

theorem integral_rootCoverMeasure [dt.IsHaarMeasure] {f : rootCover d → ℂ} (hf : Continuous f) :
    ∫ p, f p ∂rootCoverMeasure dt hl =
      ∫ z, (f (rootSection d z) + f ((rootSplit hl).symm (z, -1))) / 2 ∂dt := by
  have hc := hf.comp (rootSplit_symm_continuous hl)
  have hi := hc.integrable_of_hasCompactSupport (μ := dt.prod signProbability)
    (HasCompactSupport.of_compactSpace _)
  rw [rootCoverMeasure, integral_map (rootSplit_symm_continuous hl).measurable.aemeasurable
    hf.aestronglyMeasurable, integral_prod (fun x => f ((rootSplit hl).symm x)) hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_signProbability]
  have he : (rootSplit hl).symm (z, 1) = rootSection d z :=
    (rootSplit hl).symm_apply_eq.mpr (rootSplit_section hl z).symm
  rw [he]

end Cover

end Langlands.Endoscopy.EllipticSL2
