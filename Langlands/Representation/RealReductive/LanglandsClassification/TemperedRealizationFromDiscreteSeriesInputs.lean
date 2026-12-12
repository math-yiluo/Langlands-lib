import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationFromMinimalExponentsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalParabolicCoinvariantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ImaginaryFaceZeroLeviQuotient
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicFrobenius
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedHarishChandraSubmoduleRealization
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromMinimalExponentsStatement
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.UnitaryInductionTemperedStatement
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Tempered realization via imaginary induction from discrete series -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem injective_parabolicFrobenius (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (X : GKModule.{u, v, w'} R) (hX : X.IsIrreducible)
    (hMap : P.HasParabolicCoinvariantMap σ ν X)
    (hAdm : IsAdmissibleLC (P.normalizedInduction σ ν).action R.maximalCompact) :
    let V := (P.normalizedInduction σ ν).toFrechet
    let M := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
      (isHarishChandraModuleOf_harishChandra R V)
    ∃ T : X.Space →ₗ[ℂ] M.Space, X.IsIntertwiner M T ∧ Function.Injective T := by
  intro V M
  obtain ⟨A, hA, hK, hLevi, hSplit⟩ := hMap
  let S := A.comp (X.nilradicalPower P 1).mkQ
  have hS : S ≠ 0 := by
    intro hZero
    apply hA
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (X.nilradicalPower P 1) q
    exact LinearMap.congr_fun hZero x
  obtain ⟨T, hT, hKer, _⟩ := P.parabolicFrobenius σ ν X S normalizedInductionSmoothComparison
    hAdm (fun k x => hK k (Submodule.Quotient.mk x))
    (fun Z x => hLevi Z (Submodule.Quotient.mk x))
    (fun H x => hSplit H (Submodule.Quotient.mk x)) (by
      intro Z hZ x
      have hMem := X.lieAction_mem_nilradicalPower_one P (P.one_tmul_mem_complexNilradical hZ) x
      change A (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hMem, map_zero])
  have hNonzero : T ≠ 0 := by
    intro hZero
    rw [hZero, LinearMap.ker_zero] at hKer
    exact hS (LinearMap.ker_eq_top.mp (top_le_iff.mp hKer))
  refine ⟨T, hT, LinearMap.ker_eq_bot.mp ?_⟩
  rcases hX.2 hT.stableKernel.val hT.stableKernel.prop.1 hT.stableKernel.prop.2 with hBot | hTop
  · exact hBot
  · exact ((hT.stableKernel_lt_top hNonzero).ne (Subtype.ext hTop)).elim

/-- Ordinary minimal coinvariants, temperedness of unitary induction, and the
strict-exponent discrete-series criterion give tempered realization from
nonnegative exponents. -/
def TemperedRealizationFromDiscreteSeriesInputsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  CasselmanNilradicalQuotientStatement.{u, v, w'} →
  UnitaryInductionTemperedStatement.{u, v, w} →
  (∀ P : ParabolicPair R,
    DiscreteSeriesRealizationFromMinimalExponentsStatement.{u, v, w, w'} P.zeroLevi) →
  TemperedRealizationFromMinimalExponentsStatement.{u, v, w, w'} R

set_option maxHeartbeats 600000 in
theorem temperedRealizationFromDiscreteSeriesInputs :
    TemperedRealizationFromDiscreteSeriesInputsStatement.{u, v, w, w'} R := by
  intro hCasselman hInductionTemp hDiscrete hInner X hX hAdm P₀ hMin hNonneg
  obtain ⟨hFinite, hProper⟩ := hCasselman 𝔸 G R hInner P₀ hMin X hAdm
    (X.isFinitelyGenerated_of_isIrreducible hX) hX.1
  obtain ⟨H, hH, ν, Y, S, hImaginary, hY, hSurj, hIntertwiner, hSplit, hStrict⟩ :=
    X.imaginaryFaceZeroLeviQuotient hX P₀ hMin hFinite hProper hNonneg
  let P := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  have hInnerP := P.zeroLevi_isInnerType (langlandsDecomposition 𝔸 G R P hInner).2.2.1
  have hAdmY :=
    Y.isAdmissible_of_isIrreducible_of_centralCharacterAdmissibility
      centralCharacterAdmissibility hInnerP hY
  obtain ⟨δ, hδ, ⟨e, he⟩⟩ := hDiscrete P hInnerP P.zeroLevi_zeroGroup_eq_top Y hY hAdmY L
    (P₀.zeroLeviMinimalPair_isMinimal P hMin hFace.splitPart_le) hStrict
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
  have hIndUnitary := P.isUnitary_normalizedInduction δ ν hInner hUnitaryδ hImaginary
  obtain ⟨T, hT, hTInj⟩ := injective_parabolicFrobenius P δ ν X hX hMap hIndAdm
  let : MeasurableSpace R.zeroGroup := borel _
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  let : T2Space G := t2Space_group R
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure R.zeroGroup).IsHaarMeasure
  have hIndTemp := hInductionTemp 𝔸 G R P μM μ δ ν hInner hUnitaryδ
    (isTempered_of_isDiscreteSeries hSquare) hImaginary
  obtain ⟨σ, hσ, hσTemp, hEquiv⟩ :=
    temperedHarishChandraSubmoduleRealization.{u, v, max v w, w', w}
      (R := R) μ (P.normalizedInduction δ ν)
      hIndAdm hIndUnitary hIndTemp X hX T hT hTInj
  exact ⟨σ, hσ, hEquiv, μ, inferInstance, hσTemp⟩

end Langlands.RealReductive
