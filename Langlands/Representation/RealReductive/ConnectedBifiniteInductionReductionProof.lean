import Langlands.Representation.RealReductive.BifiniteExtremalFace
import Langlands.Representation.RealReductive.BifiniteInductionObstruction
import Langlands.Representation.RealReductive.ConnectedBifiniteInductionReductionStatement
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof

/-! # Infinitesimal induction from bifinite coefficient bounds -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive
open BifiniteInduction
open private injective_parabolicFrobenius from
  Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromDiscreteSeriesInputs
open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

set_option maxHeartbeats 1200000 in
theorem connectedBifiniteInductionReduction : ConnectedBifiniteInductionReductionStatement.{u,v,w} := by
  intro hAsym hCasselman hDiscrete 𝔸 _ _ _ _ _ G _ _ _ _ R _ _ μ _ π hz hadm hirr hLp
  have hInner := R.isInnerType_of_connectedSpace
  let X := GKModule.ofHilbertRepresentation R π
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hX : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf (H := π) hadm hirr hHC
  have hAdm : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf (H := π) hadm hHC
  obtain ⟨P₀, hMin⟩ := minimalParabolicPairExistence 𝔸 G R
  obtain ⟨hFinite, hProper⟩ := hCasselman 𝔸 G R hInner P₀ hMin X hAdm
    (X.isFinitelyGenerated_of_isIrreducible hX) hX.1
  have hNonneg : ∀ ξ ∈ X.splitCoinvariantExponents P₀, ∀ B ∈ P₀.closedPositiveChamber,
      0 ≤ (ξ B).re := by
    intro ξ hξ B hB
    by_contra! hneg
    have hTemp (P : ParabolicPair R) :
        TemperedRealizationFromMinimalExponentsStatement.{u,v,w,w} P.zeroLevi :=
      temperedRealizationFromDiscreteSeriesInputs hCasselman unitaryInductionTempered
        (fun Q => hDiscrete 𝔸 _ Q.zeroLevi)
    obtain ⟨P, hFace, σ, ν, hData, hPos, hMap⟩ :=
      growing_dual_of_negative X hTemp hInner hX P₀ hMin hFinite hξ hB hneg
    have hIndAdm := P.isAdmissible_normalizedInduction_of_isIrreducible σ ν
      (isUnitary_of_temperedInducing P σ hData.1) hData.1.1
    obtain ⟨T, hT, hInj⟩ := injective_parabolicFrobenius P σ ν X hX hMap hIndAdm
    have hZero : T = 0 := intertwiner_eq_zero hAsym hInner hz hadm hLp hMin hFace hData hPos T hT
    obtain ⟨x, hx⟩ := @exists_ne X.Space hX.1 0
    exact hx (hInj (by rw [hZero]; rfl))
  obtain ⟨H, hH, ν, Y, S, hImaginary, hY, hSurj, hIntertwiner, hSplit, hStrict⟩ :=
    X.imaginaryFaceZeroLeviQuotient hX P₀ hMin hFinite hProper hNonneg
  let P := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  have hInnerP := P.zeroLevi_isInnerType (langlandsDecomposition 𝔸 G R P hInner).2.2.1
  have hAdmY :=
    Y.isAdmissible_of_isIrreducible_of_centralCharacterAdmissibility
      centralCharacterAdmissibility hInnerP hY
  obtain ⟨δ, hδ, ⟨e, he⟩⟩ := hDiscrete 𝔸 _ P.zeroLevi hInnerP P.zeroLevi_zeroGroup_eq_top Y hY hAdmY L
    (P₀.zeroLeviMinimalPair_isMinimal P hMin hFace.splitPart_le) hStrict
  refine ⟨P, δ, ν, hδ, hImaginary, ?_⟩
  obtain ⟨hIrredδ, _, mSpace, mBorel, μM, hμM, hSquare⟩ := hδ
  let : MeasurableSpace P.zeroLevi.zeroGroup := mSpace
  let : BorelSpace P.zeroLevi.zeroGroup := mBorel
  let : μM.IsHaarMeasure := hμM
  have hUnitaryδ : δ.IsUnitary := by
    intro m x y
    have hm : m ∈ P.zeroLevi.zeroGroup := by
      rw [P.zeroLevi_zeroGroup_eq_top]
      exact Subgroup.mem_top m
    exact hSquare.1 ⟨m, hm⟩ x y
  let A := e.toLinearMap.comp S
  have hA : A ≠ 0 := by
    obtain ⟨y, hy⟩ := @exists_ne Y.Space hY.1 0
    obtain ⟨q, rfl⟩ := hSurj y
    intro hZero
    apply hy (e.injective ?_)
    change A q = e 0
    rw [hZero, LinearMap.zero_apply, map_zero]
  have hMap : P.HasParabolicCoinvariantMap δ ν X := by
    refine ⟨A, hA, ?_, ?_, ?_⟩
    · intro k q
      exact (congrArg e (hIntertwiner.1 k q)).trans (he.1 k (S q))
    · intro Z q
      let Zc := (1 : ℂ) ⊗ₜ[ℝ] Z
      exact (congrArg e (hIntertwiner.2 Zc q)).trans (he.2 Zc (S q))
    · intro B q
      exact (congrArg e (hSplit B q)).trans (e.map_smul _ _)
  have hIndAdm := P.isAdmissible_normalizedInduction_of_isIrreducible δ ν hUnitaryδ hIrredδ
  obtain ⟨T, hT, hTInj⟩ := injective_parabolicFrobenius P δ ν X hX hMap hIndAdm
  refine ⟨T, ?_, hT⟩
  intro hZero
  obtain ⟨x, hx⟩ := @exists_ne X.Space hX.1 0
  exact hx (hTInj (by rw [hZero]; rfl))

end Langlands.RealReductive
