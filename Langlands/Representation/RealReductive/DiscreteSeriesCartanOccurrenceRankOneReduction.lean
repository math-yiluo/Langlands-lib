import Langlands.Representation.RealReductive.CartanOccurrenceDifferential
import Langlands.Representation.RealReductive.DiscreteSeriesCartanOccurrenceRankOneStatement
import Langlands.Representation.RealReductive.EllipticCartanLocalRepresentations
import Langlands.Representation.RealReductive.IdentityComponentLimitConjugation
import Langlands.Representation.RealReductive.RhoCoverDifferentialExistence

/-! # Reduction of rank-one elliptic Cartan occurrence -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Local regular-parameter existence, limit existence, the compact Cartan formula
for limits, and character regularity suffice for rank-one occurrence. -/
def DiscreteSeriesCartanOccurrenceRankOneReductionStatement (R : RealReductiveGroup A G) : Prop :=
  HarishChandraRegularCharacterStatement.{u, u, v, w} →
  (∀ hc : R.IsConnectedRealPoints,
    let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
    DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w} S) →
  (∀ hc : R.IsConnectedRealPoints,
    let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
    NondegenerateLimitExistenceRankOneStatement.{u, v, w} S) →
  LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R →
  DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w} R

namespace RealReductiveGroup

variable {R : RealReductiveGroup A G}

/-- The singular differential case gives a nondegenerate limit whose original
Hilbert norm is invariant on the norm-one group. -/
theorem exists_ellipticCartanLimit_of_singularDifferential_rankOne
    (hc : R.IsConnectedRealPoints) (hRank : R.HasSplitRankAtMostOne)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hell : R.IsEllipticCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hExist : NondegenerateLimitExistenceRankOneStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent)
    (hFormula : LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hSing : ¬ R.IsRegularParameter h lam) :
    let hI := connectedRealPointsInnerType A G R hc
    ∃ (δ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      R.IsNondegenerateLimitModuloSplit hI 1 δ ∧ IsUnitaryOnZeroGroup R δ ∧
      IsRegularCharacterFunction δ 1 μ Θ ∧ ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c := by
  let hI := connectedRealPointsInnerType A G R hc
  obtain ⟨_, τ, Φ, hIrr, hU, hLimit, hND, hΦ, hNum⟩ :=
    exists_identityComponentCartanLimit_with_prescribedNumerator hc hell hP hRank hHC hExist
      hFormula μ hη hNo hLam hSing
  exact exists_induced_ellipticCartanLimit hc hell hP hHC μ hU hIrr hΦ hη.1 hNo hNum
    (fun q => (R.zeroReductive hI).exists_identityComponentCartanLimit_conjNormal
      (R.zeroGroup_identityComponent_zeroReductive hI) hLimit hND q.out)

end RealReductiveGroup

open RealReductiveGroup in
theorem discreteSeriesCartanOccurrenceRankOneReduction (R : RealReductiveGroup A G) :
    DiscreteSeriesCartanOccurrenceRankOneReductionStatement.{u, v, w} R := by
  intro hHC hRegular hLimit hFormula hRank hc hI h hell P hP μ hμ η hη hNo
  let : μ.IsHaarMeasure := hμ
  obtain ⟨lam, hLam⟩ := R.exists_isRhoCoverDifferential hc hell.1 hP hη.1
  apply R.exists_cartanOccurrence_of_differential_cases hI hell.1.1 μ hLam
  · intro hReg
    obtain ⟨δ, Θ, hDS, hΘ, hCoeff⟩ :=
      exists_ellipticCartanDiscreteSeries_of_regularDifferential hc hell hP hHC
        (hRegular hc) μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, hDS, hΘ, hCoeff⟩
  · intro hSing
    obtain ⟨δ, Θ, hδ, _, hΘ, hCoeff⟩ :=
      exists_ellipticCartanLimit_of_singularDifferential_rankOne hc hRank hell hP hHC
        (hLimit hc) hFormula μ hη hNo hLam hSing
    exact ⟨δ, 1, Θ, hδ, hΘ, hCoeff⟩

end Langlands.RealReductive
