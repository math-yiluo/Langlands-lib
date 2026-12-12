import Langlands.Representation.RealReductive.CartanCentralLeviOccurrence
import Langlands.Representation.RealReductive.DiscreteSeriesCartanOccurrenceRankOneReduction
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof

/-! # Unitary elliptic Cartan occurrence in split rank at most one -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every genuine elliptic Cartan cover character without a negative imaginary
stabilizer occurs with a nonzero coefficient and a unitary witness on the zero group. -/
def HasUnitaryEllipticOccurrence (R : RealReductiveGroup A G) (hc : R.IsConnectedRealPoints) :
    Prop :=
  ∀ (h : LieSubalgebra ℝ R.lieAlgebra), R.IsEllipticCartan h →
    ∀ (P : Finset (h →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem h P →
    ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∀ (η : R.rhoCover h P →* ℂˣ), R.IsGenuineRhoCoverCharacter h P η →
      ¬ R.HasNegativeImaginaryStabilizer h P η →
      R.HasUnitaryRhoCoverCoefficient.{u, v, w}
        (connectedRealPointsInnerType A G R hc) h P μ η

variable {R : RealReductiveGroup A G}

/-- Local discrete-series and limit existence, together with character regularity,
give the elliptic occurrence witness used in the Cartan Fourier coefficient formula. -/
theorem hasUnitaryEllipticOccurrence_of_rankOneExistence
    (hRank : R.HasSplitRankAtMostOne) (hc : R.IsConnectedRealPoints)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hRegular : DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent)
    (hLimit : NondegenerateLimitExistenceRankOneStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent) :
    R.HasUnitaryEllipticOccurrence.{u, v, w} hc := by
  classical
  intro h hell P hP μ hμ η hη hNo
  let : μ.IsHaarMeasure := hμ
  obtain ⟨lam, hLam⟩ := R.exists_isRhoCoverDifferential hc hell.1 hP hη.1
  by_cases hReg : R.IsRegularParameter h lam
  · obtain ⟨δ, Θ, hDS, hΘ, hCoeff⟩ :=
      exists_ellipticCartanDiscreteSeries_of_regularDifferential hc hell hP hHC
        hRegular μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, Or.inl hDS, hΘ, hCoeff⟩
  · obtain ⟨δ, Θ, hND, hU, hΘ, hCoeff⟩ :=
      exists_ellipticCartanLimit_of_singularDifferential_rankOne hc hRank hell hP hHC
        hLimit (limitOfDiscreteSeriesCompactCartanCharacterRankOne R) μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, Or.inr ⟨hND, hU⟩, hΘ, hCoeff⟩

end Langlands.RealReductive.RealReductiveGroup
