import Langlands.Covering.KazhdanPatterson.KPQuadraticExceptionalWhittakerUpperBoundStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameExceptionalRank
import Langlands.Covering.KazhdanPatterson.KPWhittakerImageTransfer
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPRankOneComposite
import Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralConvergence

/-! # Reduction of the GL₂ bound to the coordinate integral -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction
attribute [-instance] NormalizedTwoCocycle.Extension.instTopologicalSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (1 + 1) F) (rootsOfUnity 2 F)}

local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

set_option maxHeartbeats 3000000 in
/-- The transpose estimate for the simple integral with coordinate Haar measure suffices
for the bound on the long intertwining image with arbitrary Haar measure. -/
theorem kpQuadraticExceptionalWhittakerUpperBoundAtCover_of_transpose
    (hn : ((2 : ℕ) : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity 2 F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
    (hσ : ∀ t v : Fin (1 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hT : ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 2 F))
      (P : KPPrincipalSeriesCharacter σ D ε), IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
      ∀ (ψ : UnitaryAdditiveCharacter F) (g : σ.Extension)
        (hg : projection σ g = permutation (1 + 1) F (simpleSwap (0 : Fin 1)))
        (μF : @Measure F (borel F)) (_hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
        (_hnull : μF {0} = 0) (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
        (_hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
        [FiniteDimensional ℂ P.torusRepresentation.obj.obj],
      letI := D.topology
      letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
      letI : NonarchimedeanGroup (GeneralLinear (1 + 1) F) :=
        LocalFieldTopology.generalLinear_nonarchimedean F (1 + 1)
      letI : T2Space (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_t2Space F (1 + 1)
      letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
      letI : T2Space σ.Extension := D.t2Space
      ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
        (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
        [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
        Module.finrank ℂ (LinearMap.range (kpWhittakerTranspose hn ψ I μ)) ≤ 1) :
    KPQuadraticExceptionalWhittakerUpperBoundAtCover σ H c hn hA hσ := by
  intro D ε P hexc g
  have hw : (Fin.revPerm : Equiv.Perm (Fin (1 + 1))) = simpleSwap (0 : Fin 1) := by
    ext i
    fin_cases i <;> rfl
  rw [hw]
  intro hg U μ hμ I hI ψ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (1 + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (1 + 1)
  let : T2Space (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_t2Space F (1 + 1)
  let : LocallyCompactSpace (GeneralLinear (1 + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (1 + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj := P.finiteDimensional_torusRepresentation hn
  have : FiniteDimensional ℂ (P.weylTwist hg).torusRepresentation.obj.obj :=
    (P.weylTwist hg).finiteDimensional_torusRepresentation hn
  let : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  have : BorelSpace (kpWhittakerSubgroup σ D hn) := ⟨rfl⟩
  have : LocallyCompactSpace (kpWhittakerSubgroup σ D hn) :=
    (kpParabolicTriple σ D hn (singletons (1 + 1))).closed_U.locallyCompactSpace
  let K : TopologicalSpace.PositiveCompacts (kpWhittakerSubgroup σ D hn) := Classical.arbitrary _
  let μW : Measure (kpWhittakerSubgroup σ D hn) := Measure.haarMeasure K
  have hμW : μW.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K
  have : μW.IsMulRightInvariant := kpWhittaker_isMulRightInvariant D hn μW hμW
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μF : Measure F := Measure.addHaar
  have hnull : μF {0} = 0 := measure_singleton_eq_zero hϖ μF 0
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  let s := simpleSwap (0 : Fin 1)
  have hroot := kpTameRootCondition_of_exceptional H c hA hσ hexc s
  have hPow : P.PowerRootCondition hn ϖ₀ s :=
    P.powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab => (hroot a b hab hwab).2
  obtain ⟨J, hJ⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF inferInstance hπ _
    s rfl P g hg hPow
  have hJ0 := HasKPIntertwiningIntegral.ne_zero hn
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF inferInstance).1 hJ
  have hI0 := HasKPIntertwiningIntegral.ne_zero hn hμ hI
  have hreg := isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ _ hexc
  rw [rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter hn ψ rfl rfl hreg
    I J hI0 hJ0, rank_kpWhittakerFunctionals_intertwinerImage hn ψ J μW, ← Module.finrank_eq_rank]
  exact_mod_cast hT D ε P hexc ψ g hg μF inferInstance hnull J hJ μW

end Langlands.KazhdanPatterson
