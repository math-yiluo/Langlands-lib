import Langlands.Representation.Archimedean.FiniteIndexSquareIntegrableRestrictionStatement
import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof

/-! # Square-integrability under restriction to an open subgroup of finite index -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [IsTopologicalGroup G] [BorelSpace G] [CompleteSpace E]

/-- The finite-index irreducible constituent inherits square-integrability for
the pulled-back Haar measure. -/
theorem finiteIndexSquareIntegrableRestriction :
    FiniteIndexSquareIntegrableRestrictionStatement (G := G) (E := E) := by
  intro H _ _ _ hH μ hμ π hcont hunit hirr hLp
  let : μ.IsHaarMeasure := hμ
  have hopen := hH.isOpenEmbedding_subtypeVal
  have hmeas : MeasurableEmbedding (Subtype.val : H → G) := hopen.measurableEmbedding
  refine ⟨Measure.IsHaarMeasure.comap (mH := inferInstance) (f := H.subtype) μ hopen, ?_⟩
  obtain ⟨M, hclosed, hM, hirrM⟩ := finiteIndexUnitaryRestriction H π hunit hirr
  have hcontH : IsContinuousRepresentation (π.comp H.subtype) :=
    hcont.comp (continuous_subtype_val.prodMap continuous_id)
  refine ⟨M, hclosed, hM, isContinuousRepresentation_invariantSubmodule _ _ _ hcontH,
    hirrM, inner_invariantSubmoduleRepresentation _ _ _ (fun h => hunit (h : G)), ?_⟩
  intro x y
  change MemLp ((fun g : G => ⟪(x : E), π g (y : E)⟫_ℂ) ∘ Subtype.val) 2
    (μ.comap (Subtype.val : H → G))
  apply hmeas.memLp_map_measure_iff.mp
  rw [hmeas.map_comap]
  exact (hLp (x : E) (y : E)).restrict _

end Langlands.Archimedean
