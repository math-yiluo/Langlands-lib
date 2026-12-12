import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-! # Common domains for compact-finite Kazhdan–Patterson sections

The four conclusions of `KPCoverSmoothSectionsStatement` restricted throughout to
sections finite under the archimedean compact subgroup. In particular the intertwining
operators take values in the restricted space for the conjugate character.
-/

noncomputable section

universe u

open Filter MeasureTheory CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
  Langlands.Analysis.Meromorphic Langlands.GroupScheme
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite IsSmoothFunction IsCenterFinite
  HasModerateGrowth)
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)
  [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (haar : @Measure (Adeles K) (borel (Adeles K)))

set_option quotPrecheck false

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "ℰ" => kpNumberFieldEisensteinSeries hζ c hc ρ hJ s hs hcoeff hTor
local notation "𝓕₀" => kpNumberFieldEisensteinSections hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
local notation "𝒦" => kpArchimedeanCompact K r
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮
    (kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)) haar w

local notation "𝓕" => fun ω => {f ∈ 𝓕₀ ω | IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f}

/-- Eisenstein continuation on one domain for all compact-finite sections, with local
Fréchet meromorphy for every choice of differential and growth data. -/
def KPCoverKFiniteEisensteinMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∃ (Eis : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      ∀ f ∈ (𝓕) ω,
        IsKPEisensteinContinuation 𝒫 ℰ f (Eis f) ∧
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis f ν g) U) ∧
        ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
          (hrho : IsClosedSubgroup rho)
          (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
          (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
          IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection 𝒟)
            (kpCoverRationalLift 𝒟 𝒮) (Eis f)
            (fun φ => IsSmoothFunction (kpCoverProjection 𝒟) φ ∧
              IsCenterFinite hsmooth hcalc (kpCoverProjection 𝒟) φ ∧
              HasModerateGrowth rho (kpCoverProjection 𝒟) φ)


/-- Intertwining continuation on a common domain with compact-finite values. -/
def KPCoverKFiniteIntertwiningMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∃ (Mw : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      ∀ f ∈ (𝓕) ω,
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw f ν g) U) ∧
        (∀ ν ∈ U, Mw f ν ∈ (𝓕) ω₁) ∧ IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (Mw f)


/-- Functional equation for arbitrary continuations on the compact-finite spaces. -/
def KPCoverKFiniteFunctionalEquation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ f ∈ (𝓕) ω,
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP →
    ∀ (M' : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM) →
      (∀ ν ∈ DM, M' ν ∈ (𝓕) ω₁) → IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M' →
    ∀ (EQ : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (DQ : Set (Fin r → ℂ)),
      (∀ h ∈ (𝓕) ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ h ν g) DQ) →
      (∀ h ∈ (𝓕) ω₁, IsKPEisensteinContinuation 𝒫 ℰ h (EQ h)) →
    ∀ ν ∈ DP ∩ DM, kpWeylParameter w ν ∈ DQ → EP ν = EQ (M' ν) (kpWeylParameter w ν)


/-- Root hyperplane bounds for both continuations of a compact-finite section. -/
def KPCoverKFiniteRootHyperplaneSingularities : Prop :=
  letI := (𝒟).adelicTopology
  (∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l → ∀ w : Equiv.Perm (Fin r),
    ∀ f ∈ (𝓕) ω,
    ∀ (M' : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M' → IsKPRootHyperplaneBounded M' DM) ∧
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ f ∈ (𝓕) ω,
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP → IsKPRootHyperplaneBounded EP DP

end WeilHilbertSymbol

/-- Common-domain Bernstein–Lapid conclusions for compact-finite KP Borel sections. -/
def KPCoverKFiniteSectionsStatement : Prop :=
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
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (haar : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar haar →
    WeilHilbertSymbol.KPCoverKFiniteEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff
        hTor ε hOpen hπ ∧
      WeilHilbertSymbol.KPCoverKFiniteIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff
        hTor ε hOpen hπ haar ∧
      WeilHilbertSymbol.KPCoverKFiniteFunctionalEquation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ
        haar ∧
      WeilHilbertSymbol.KPCoverKFiniteRootHyperplaneSingularities hζ c hc ρ hJ s hs hcoeff hTor ε
        hOpen hπ haar

end Langlands.KazhdanPatterson

