import Langlands.Representation.RealReductive.CartanUnitaryEllipticOccurrence
import Langlands.Representation.RealReductive.CartanOccurrenceDifferential
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceProof
import Langlands.Representation.RealReductive.RhoCoverDifferentialExistence

/-! # Occurrence of genuine characters on an elliptic Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup Langlands.Archimedean MeasureTheory
open private exists_unitaryEllipticCartanLimit_of_singularDifferential from
  Langlands.Representation.RealReductive.CartanUnitaryEllipticOccurrence

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]

/-- A genuine character without a negative Weyl stabilizer occurs with
nonzero coefficient, in a discrete series for regular differential and a
nondegenerate limit for singular differential. -/
theorem discreteSeriesCartanOccurrence (R : RealReductiveGroup A G) :
    DiscreteSeriesCartanOccurrenceStatement.{u,v,w} R := by
  intro hc hI h hell P hP μ hμ η hη hNo
  let : μ.IsHaarMeasure := hμ
  let S := (R.zeroReductive hI).identityComponent
  obtain ⟨lam, hLam⟩ := R.exists_isRhoCoverDifferential hc hell.1 hP hη.1
  apply R.exists_cartanOccurrence_of_differential_cases hI hell.1.1 μ hLam
  · intro hReg
    obtain ⟨δ, Θ, hDS, hΘ, hCoeff⟩ :=
      exists_ellipticCartanDiscreteSeries_of_regularDifferential hc hell hP
        harishChandraRegularCharacter.{u,u,v,w}
        (fullSliceRegularParameterExistence_of_fundamentalSeries S compactCartanFundamentalSeries
          (blattnerCartanTrace S)) μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, hDS, hΘ, hCoeff⟩
  · intro hSing
    obtain ⟨δ, Θ, hδ, _, hΘ, hCoeff⟩ :=
      exists_unitaryEllipticCartanLimit_of_singularDifferential hc hell hP
        harishChandraRegularCharacter.{u,u,v,w} (nondegenerateLimitExistence S) μ hη hNo hLam hSing
    exact ⟨δ, 1, Θ, hδ, hΘ, hCoeff⟩

end Langlands.RealReductive
