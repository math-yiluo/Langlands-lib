import Langlands.Representation.RealReductive.CartanFourierCoefficientEllipticReduction
import Langlands.Representation.RealReductive.CartanRankOneUnitaryOccurrence
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.IdentityComponentConstituentTraceClass
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterProof

/-! # Unitary elliptic Cartan occurrence from local parameter existence -/

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace RealReductiveGroup

section Singular

variable (hc : R.IsConnectedRealPoints) {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "R₀" => R.zeroReductive hI
local notation "S" => identityComponent R₀
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "t" => identityComponentCartanSubalgebra R₀ (R.zeroCartanSubalgebra hI h)
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

private theorem exists_unitaryEllipticCartanLimit_of_singularDifferential
    (hell : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hExist : NondegenerateLimitExistenceStatement.{u, v, w} (S))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hSing : ¬ R.IsRegularParameter h lam) :
    ∃ (δ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      R.IsNondegenerateLimitModuloSplit hI 1 δ ∧ IsUnitaryOnZeroGroup R δ ∧
      IsRegularCharacterFunction δ 1 μ Θ ∧
      ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c := by
  obtain ⟨Q, hQ, hCartan, hPositive, hDominant, hIntegral, hNondegenerate, hRegular⟩ :=
    R.exists_identityComponentZeroCartanParameter_of_isRhoCoverDifferential
      hI hc hell hP hη hNo hLam
  let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
  have hConn := connectedSpace_connectedComponentOfOne R.zeroGroup
  obtain ⟨τ, hIrr, hU, hLimit⟩ :=
    hExist hConn t (restr lam) Δ hCartan hPositive hDominant hIntegral
      (hSing ∘ hRegular.mp) hNondegenerate
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype
  have hν : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  have hS := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  let e := (S).fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)
  have hIrr₀ : (τ.restrict (S).zeroGroup).IsIrreducible :=
    ⟨hIrr.1, fun W hClosed hInv => hIrr.2 W hClosed fun g x hx => hInv (e.symm g) x hx⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hS ν hν τ 1 hIrr₀ (fun g x y => hU (g : H) x y)
  have hFormula : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Φ :=
    limitOfDiscreteSeriesCompactCartanCharacter (S) hConn t (restr lam) Δ τ hLimit ν 1 Φ hν hΦ
  have hNum := R.hasPrescribedIdentityComponentCartanNumerator_of_restrictedFormula
    hI h hc hell hP hQ hη hLam hFormula
  exact exists_induced_ellipticCartanLimit hc hell hP hHC μ hU hIrr hΦ hη.1 hNo hNum
    (fun q => (R₀).exists_identityComponentCartanLimit_conjNormal
      (R.zeroGroup_identityComponent_zeroReductive hI) hLimit hNondegenerate q.out)

end Singular

/-- Local discrete-series and limit existence on the identity component of the
norm-one group supply unitary elliptic occurrence. -/
theorem hasUnitaryEllipticOccurrence_of_existence (hc : R.IsConnectedRealPoints)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hRegular : DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent)
    (hLimit : NondegenerateLimitExistenceStatement.{u, v, w}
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
      exists_unitaryEllipticCartanLimit_of_singularDifferential hc hell hP hHC
        hLimit μ hη hNo hLam hReg
    exact ⟨δ, 1, Θ, Or.inr ⟨hND, hU⟩, hΘ, hCoeff⟩

end RealReductiveGroup

/-- Character regularity, discrete-series parametrization and prescribed limit
existence give unitary elliptic occurrence on the full Levis. -/
def UnitaryEllipticOccurrenceOnLevisReductionStatement (R : RealReductiveGroup A G) : Prop :=
  HarishChandraRegularCharacterStatement.{u, u, v, w} →
  (∀ (P : ParabolicPair R) (hc : P.leviGroup.IsConnectedRealPoints),
    let hI := connectedRealPointsInnerType A P.leviSubgroup P.leviGroup hc
    DiscreteSeriesParametrizationStatement.{u, v, w}
      (P.leviGroup.zeroReductive hI).identityComponent) →
  (∀ (P : ParabolicPair R) (hc : P.leviGroup.IsConnectedRealPoints),
    let hI := connectedRealPointsInnerType A P.leviSubgroup P.leviGroup hc
    NondegenerateLimitExistenceStatement.{u, v, w}
      (P.leviGroup.zeroReductive hI).identityComponent) →
  R.HasUnitaryEllipticOccurrenceOnLevis.{u, v, w}

theorem unitaryEllipticOccurrenceOnLevisReduction :
    UnitaryEllipticOccurrenceOnLevisReductionStatement.{u, v, w} R := by
  intro hHC hParam hLimit P hc
  let L := P.leviGroup
  let hI := connectedRealPointsInnerType A P.leviSubgroup L hc
  let S := (L.zeroReductive hI).identityComponent
  have hS := Bridge.isInnerType_identityComponent _ (L.zeroReductive_isInnerType hI)
  have hRegular := S.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    hS (hParam P hc)
  exact L.hasUnitaryEllipticOccurrence_of_existence hc hHC hRegular (hLimit P hc)

end Langlands.RealReductive
