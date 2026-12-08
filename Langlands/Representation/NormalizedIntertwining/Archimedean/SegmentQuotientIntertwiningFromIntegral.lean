import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntegralComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientPresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientScalars

/-! # The pointwise segment-quotient comparison from the convergent integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
private theorem comparisonFor_of_integralComparison {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hI : SegmentQuotientIntegralComparisonFor F S)
    (hscalar : ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
      ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
      (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
      ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        SegmentQuotientScalarComparison F S c n k π x J τ w') :
    SegmentQuotientComparisonFor F S := by
  intro c m n k π hπ x J hJ τ w' σ μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂
  obtain ⟨E₁, E₂, e₁, e₂, hE₁, hE₂, hi₁, hi₂, hrange, hchamber⟩ :=
    hI c m n k π hπ x J hJ τ w'
  refine ⟨⟨E₁, E₂, e₁, e₂, hE₁, hE₂, hi₁, hi₂, hrange, fun P hP => ?_⟩,
    hscalar c m n k π hπ x J hJ τ w'⟩
  have hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks (B := S₃) σ wρ) i).gkRep :=
    fun i => (hπ _).1.2
  exact exists_segmentQuotientUnnormalizedPresentation n k x τ w' (S.selfDualMeasure c)
    J wρ P hP hadm E₁ E₂ e₁ e₂ hE₁ hE₂ hi₂ hchamber

/-- The pointwise statement follows from segment realization, the convergence-chamber
comparison, and real Langlands quotient uniqueness. -/
def SegmentQuotientIntertwiningAtPointFromIntegralStatement : Prop :=
  DiscreteSeriesSegmentRealizationStatement → SegmentQuotientIntegralComparisonStatement →
    RealLanglandsQuotientUniqueStatement.{0} → SegmentQuotientIntertwiningAtPointStatement

/-- Transport the convergent integral, identify normalizing factors, and specialize at the
point of holomorphy. -/
theorem segmentQuotientIntertwiningAtPointFromIntegral :
    SegmentQuotientIntertwiningAtPointFromIntegralStatement := by
  rintro hrealize ⟨hℝ, hℂ⟩ hu
  apply segmentQuotientIntertwiningAtPointReduction hrealize
  exact ⟨comparisonFor_of_integralComparison hℝ
      (fun c _ => realSegmentQuotientScalarComparison hu c),
    comparisonFor_of_integralComparison hℂ
      (fun c _ => complexSegmentQuotientScalarComparison c)⟩

end Langlands.NormalizedIntertwining.Archimedean
