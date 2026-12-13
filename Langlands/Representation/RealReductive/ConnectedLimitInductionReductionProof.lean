import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedHarishChandraSubmoduleRealization
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof

/-! # Tempered realization of limits by normalized induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- Realize a nondegenerate limit in a tempered induction using its bifinite coefficients
and the irreducibility of its Harish-Chandra module. -/
theorem connectedLimitInductionReduction :
    ConnectedLimitInductionReductionStatement.{u, v, w} := by
  intro hSimple hCoeff hInd 𝔸 _ _ _ _ _ G _ _ _ _ R _ _ μ _ 𝔥 lam Δ δ hLim hND
  have hTop := R.zeroGroup_eq_top_of_isCompactCartan hLim.1
  have hInner := R.isInnerType_of_connectedSpace
  have hAdm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hLim
  have hX := hSimple 𝔸 G R 𝔥 lam Δ δ hLim hND
  have hδ : δ.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := δ.toFrechet) hAdm
      (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).mpr hX
  obtain ⟨P, σ, ν, hσ, hν, T, hTne, hT⟩ := hInd 𝔸 G R μ δ hTop hAdm hδ
    (hCoeff 𝔸 G R μ 𝔥 lam Δ δ hLim hδ)
  have hInj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rcases hX.2 hT.stableKernel.val hT.stableKernel.prop.1 hT.stableKernel.prop.2 with h | h
    · exact h
    · exact ((hT.stableKernel_lt_top hTne).ne (Subtype.ext h)).elim
  obtain ⟨hIrr, _, mM, bM, μM, hμM, hDS⟩ := hσ
  let : MeasurableSpace P.zeroLevi.zeroGroup := mM
  let : BorelSpace P.zeroLevi.zeroGroup := bM
  let : μM.IsHaarMeasure := hμM
  have hU : σ.IsUnitary := by
    intro m x y
    apply hDS.1 ⟨m, ?_⟩ x y
    rw [P.zeroLevi_zeroGroup_eq_top]
    exact Subgroup.mem_top m
  have hIndAdm := P.isAdmissible_normalizedInduction_of_isIrreducible σ ν hU hIrr
  have hIndU := P.isUnitary_normalizedInduction σ ν hInner hU hν
  have hIndTemp := unitaryInductionTempered 𝔸 G R P μM μ σ ν hInner hU
    (isTempered_of_isDiscreteSeries hDS) hν
  obtain ⟨δ₀, hIrr₀, hTemp, hEquiv⟩ :=
    temperedHarishChandraSubmoduleRealization.{u, v, max v w, w, w} (R := R) μ
      (P.normalizedInduction σ ν) hIndAdm hIndU hIndTemp
      (GKModule.ofHilbertRepresentation R δ) hX T hT hInj
  refine ⟨δ₀, hIrr₀, ?_, hTemp, hEquiv⟩
  intro g x y
  apply hTemp.1 ⟨g, ?_⟩ x y
  rw [hTop]
  exact Subgroup.mem_top g

end Langlands.RealReductive
