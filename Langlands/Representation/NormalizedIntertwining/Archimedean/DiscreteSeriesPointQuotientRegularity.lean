import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientDivision
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReduction

/-! # Quotient regularity in the discrete-series segment diagram -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The cross-segment inversion denominator and local image equality give a
regular presentation on the embedded induction of the segment quotients. -/
theorem discreteSeriesQuotientRegularityViaImages_of_adjacentRootPresentation
    (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hC : RestrictedCocycleFor F S)
    (hT : TemperedHolomorphyOnClosedCone S)
    (hDisc : ∀ z, S.IsDiscrete z → S.exponentRe z = 0)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ))) :
    DiscreteSeriesQuotientRegularityViaImagesFor F S := by
  intro c m n k π hπ x J _ σ w' s μ S₀ SJ w B π' lam' S₃ ρ₃ lam₃ ρ₅ lam₅ H₆
    hσ P₃ P₅ _ h₅s E e he hinj hrange _ hcomp
  obtain ⟨P₆, d, ℓ, b, h₆, hd, hden⟩ :=
    exists_discreteSeries_crossSegmentPresentation_inversionFactors
      hAdj hC hT hDisc c (hε c) n k π hπ x σ w' hσ
  have hnonzero : ∃ t, ∏ p ∈ permutationInversions S₃.length σ, d p (ℓ p t + b p) ≠ 0 := by
    obtain ⟨t, ht⟩ := P₆.den_ne_zero
    exact ⟨t, hden t ▸ ht⟩
  obtain ⟨L, q, hL, hqd, hqs, hfactor⟩ :=
    exists_hyperplaneProduct_factor_of_finset_prod _ ℓ b d hd hnonzero s
  have hθ₅ : Continuous lam₅ := by
    refine continuous_pi fun j => ?_
    simp only [lam₅, lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hadm₃ (j : Fin S₃.length) : IsAdmissibleGKModule (ρ₃ j).gkRep :=
    (hπ ((segmentPosition k).symm (w' ((w * w')⁻¹ j))).1).1.2
  have hadm₅ (j : Fin (permutedShape B (σ * (w * w'))).length) :
      IsAdmissibleGKModule (ρ₅ j).gkRep :=
    (hπ ((segmentPosition k).symm (w' ((σ * (w * w'))⁻¹ j))).1).1.2
  have hnum t f := LinearMap.congr_fun (hcomp P₆ h₆ t) f
  obtain ⟨Q, hQs, hQ⟩ := exists_regularPrecompFixedChart_of_locally_equal_range
    P₃ P₅ P₆ E e he hinj hrange hnum h₅s L hL q hqd hqs
    (fun t => (hden t).trans (hfactor t)) continuous_id hθ₅ hadm₃ hadm₅
  exact ⟨Q, ⟨P₆, h₆, hQ⟩, hQs⟩

/-- The analytic quotient implication over both archimedean fields follows
from the cocycle, closed inversion cone regularity, and the real adjacent
root presentations. The complex adjacent root presentations are available
for all discrete series. -/
def DiscreteSeriesQuotientRegularityReductionStatement : Prop :=
  RestrictedCocycleStatement →
  (TemperedHolomorphyOnClosedCone realParameterSystem ∧
    TemperedHolomorphyOnClosedCone complexParameterSystem) →
  DiscreteSeriesAdjacentRootPresentationFor ℝ realParameterSystem →
  (DiscreteSeriesQuotientRegularityViaImagesFor ℝ realParameterSystem ∧
    DiscreteSeriesQuotientRegularityViaImagesFor ℂ complexParameterSystem)

theorem discreteSeriesQuotientRegularityReduction :
    DiscreteSeriesQuotientRegularityReductionStatement := by
  intro hC hT hAdj
  exact ⟨discreteSeriesQuotientRegularityViaImages_of_adjacentRootPresentation
      hAdj hC.1 hT.1 (fun _ hx => hx.1) realPairEpsilon_differentiable,
    discreteSeriesQuotientRegularityViaImages_of_adjacentRootPresentation
      discreteSeriesAdjacentRootPresentation_complex hC.2 hT.2
      (fun _ hx => hx) complexPairEpsilon_differentiable⟩

end Langlands.NormalizedIntertwining.Archimedean
