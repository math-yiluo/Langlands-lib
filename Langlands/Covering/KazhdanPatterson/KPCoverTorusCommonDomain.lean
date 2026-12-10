import Langlands.Covering.CentralCoverTorusCommonDomainReduction
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularities

/-! # The common torus domain on the adelic Kazhdan–Patterson cover -/

noncomputable section

universe u

open Filter CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GeneralLinear NumberField Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover

attribute [local instance] trivialCoefficientAction

/-- The per-covering torus common-domain property for the adelic Kazhdan–Patterson
cover of any positive degree, with its finite central projection and rational splitting. -/
def KPCoverTorusCommonDomainStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))),
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelicTopology
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelic_isTopologicalGroup
      hOpen
    CoverTorusCommonDomainStatementFor.{u, u} K (kpLinearScheme K r)
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension
      (kpCoverProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
      (kpCoverRationalLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor))

/-- The central-cover Eisenstein theorem, the constant-term criterion and the
Kazhdan–Patterson intertwining singularity property give the common torus domain. -/
def KPCoverTorusCommonDomainReductionStatement : Prop :=
  CoverEisensteinTheoremStatement.{u, u} → CoverTorusConstantTermCriterionStatement.{u, u} →
    KPCoverTorusIntertwiningSingularitiesStatement.{u} → KPCoverTorusCommonDomainStatement.{u}

/-- Specialize the per-covering reduction to the Kazhdan–Patterson datum. -/
theorem kpCoverTorusCommonDomainReduction : KPCoverTorusCommonDomainReductionStatement.{u} := by
  intro hBL hct hsing K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  exact coverTorusCommonDomainReduction hBL hct K (kpLinearScheme K r) D.cocycle.Extension
    (kpCoverProjection D) (kpCoverRationalLift D σ)
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ) (isRationalLift_kpCoverRationalLift D σ hσ)
    (hsing K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ)

end Langlands.KazhdanPatterson
