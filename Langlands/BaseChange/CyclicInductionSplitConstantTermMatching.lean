import Langlands.BaseChange.CyclicInductionSplitOrbitalDescent
import Langlands.BaseChange.NonarchimedeanParabolicOrbitalDescent

/-! # Constant terms as matching tests at split places -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands QuotientIntegration TraceFormula HarmonicAnalysis TwistedVanDijk

universe u v

attribute [local instance] LocalFieldTopology.t2Space
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
  {m d : ℕ} (hm : 0 < m) (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e) (hi : Continuous e.symm)

local notation "B" => cyclicInductionSplitBlockShape m d hm
local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "K" => integralGL F (m * d)

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (BlockShape.Levi (cyclicInductionSplitBlockShape m d hm) F)]
  [BorelSpace (BlockShape.Levi (cyclicInductionSplitBlockShape m d hm) F)]

/-- At a split place, a lower test and the pullback of its normalized constant term along
the block Levi have matching cyclic induction orbital integrals, for the normalized
ambient measure and the upper measure carried to the normalized Levi measure. -/
def CyclicInductionSplitConstantTermMatchingStatement (σ : E ≃ₐ[F] E)
    (b : Module.Basis (Fin d) F E) (e₀ : E) : Prop :=
  IsCyclicAlgebra σ d → (∀ z, e (σ z) = splitCyclicShift F d (e z)) →
  IsUnit e₀ → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
  ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
    μG K = 1 →
    μH.map (cyclicInductionSplitLeviContinuousEquiv hm e he hi) = orbitalDescentLeviHaar F B →
    ∀ φ : SchwartzBruhat G,
      AreWeightedTransferMatching (algebraRestrictionEmbedding b m) 1
        (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
          b 1 σ e₀)
        μG μH φ
        (normalizedParabolicConstantTerm F B φ ∘ cyclicInductionSplitLeviContinuousEquiv hm e he hi)

theorem cyclicInductionSplitConstantTermMatching (σ : E ≃ₐ[F] E)
    (b : Module.Basis (Fin d) F E) (e₀ : E) :
    CyclicInductionSplitConstantTermMatchingStatement hm e he hi σ b e₀ := by
  intro hσ hShift hUnit hEig μG _ μH _ hK hμH φ
  refine cyclicInductionSplitOrbitalDescent hm e he hi σ b e₀ _ μG μH φ _ hσ hShift hUnit hEig
    (fun t => (LocalField.residueNormalizedAbsoluteValue F).nonneg t) ?_
  intro z hz μA _ _ μZ _ _ νA νZ hνA hνZ hcent
  rw [hμH] at hνA
  exact nonarchimedeanParabolicOrbitalDescent B μG hK z hz μA μZ νA νZ hνA hνZ hcent φ

end Langlands.BaseChange
