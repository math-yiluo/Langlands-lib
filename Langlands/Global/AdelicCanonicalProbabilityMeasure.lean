import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.AdelicRestrictionSplitCentreFiniteVolumeProof
import Langlands.Global.AdelicGroupPolish

/-! # Probability normalization on the canonical automorphic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.RestrictionSplitCentre

open NumberField Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "X" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G

/-- Normalize the canonical quotient measure by its total mass. -/
def canonicalProbabilityMeasure : Measure X :=
  (μ univ)⁻¹ • μ

variable {G} (hG : IsConnectedReductive G)

include hG in
theorem canonicalMeasure_isFiniteMeasure : IsFiniteMeasure μ :=
  connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)

include hG in
theorem canonicalMeasure_univ_pos : 0 < μ univ := by
  letI := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hG
  exact isOpen_univ.measure_pos μ ⟨LeftCosetSpace.mk (canonicalRationalSubgroup F G) 1, mem_univ _⟩

include hG in
theorem canonicalProbabilityMeasure_isProbabilityMeasure :
    IsProbabilityMeasure (canonicalProbabilityMeasure G) := by
  letI := canonicalMeasure_isFiniteMeasure hG
  exact ⟨by
    rw [canonicalProbabilityMeasure, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (canonicalMeasure_univ_pos hG).ne' (measure_ne_top μ _)]⟩

include hG in
theorem canonicalProbabilityMeasure_rightInvariant :
    QuotientRightInvariant F G (canonicalProbabilityMeasure G) := by
  intro g
  have hg := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g
  refine ⟨hg.measurable, ?_⟩
  rw [canonicalProbabilityMeasure, Measure.map_smul _ hg.measurable.aemeasurable, hg.map_eq]

include hG in
theorem canonicalProbabilityMeasure_isOpenPosMeasure :
    (canonicalProbabilityMeasure G).IsOpenPosMeasure := by
  letI := canonicalMeasure_isFiniteMeasure hG
  letI := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hG
  exact Measure.isOpenPosMeasure_smul μ (by simp [measure_ne_top μ univ])

end Langlands.Global.RestrictionSplitCentre
