import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleStatement

/-!
# The continued Borel constant term for compact-finite Kazhdan–Patterson sections

The formula in `KPCoverKFiniteConstantTermStatement` restricts to the sections of
`KPCoverEisensteinInstanceStatement`. Finiteness is imposed only on the initial section.
-/

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

noncomputable section

universe u

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Langlands.GroupScheme
open scoped Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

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

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "ℰ" => kpNumberFieldEisensteinSeries hζ c hc ρ hJ s hs hcoeff hTor
local notation "𝓕₀" => kpNumberFieldEisensteinSections hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection 𝒟
local notation "ℬ" =>
  kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮 ℬ haar w

/-- For each compact-finite section, the Borel constant term of any continuation `EP` is the sum of
the continued intertwining terms with their Weyl-transformed flat twists. The equality holds
on the intersection of the holomorphy domains of `EP` and the continuations `M' w`
(Bernstein–Lapid, (6.17) and §8.5, and Kazhdan–Patterson, Proposition II.1.2). -/
def KPCoverKFiniteConstantTerm : Prop :=
  letI := (𝒟).adelicTopology
  letI : CompactSpace (AdeleQuotient K) := Langlands.Global.compactSpace_adeleQuotient K
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) (kpArchimedeanCompact K r) f →
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP →
    ∀ (M' : Equiv.Perm (Fin r) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (DM : Equiv.Perm (Fin r) → Set (Fin r → ℂ)),
      (∀ w g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' w ν g) (DM w)) →
      (∀ w, IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (M' w)) →
    ∀ ν ∈ DP, (∀ w, ν ∈ DM w) → ∀ g : (𝒟).cocycle.Extension,
      borelConstantTerm ℬ (EP ν) g =
        ∑ w : Equiv.Perm (Fin r), flatBorelFamily 𝒫 (M' w ν) (kpWeylParameter w ν) g

end WeilHilbertSymbol

/-- The Borel constant-term formula for continued Eisenstein series of compact-finite sections of
the adelic Kazhdan–Patterson cover, for the data of `KPCoverEisensteinInstanceStatement`. -/
def KPCoverKFiniteConstantTermStatement : Prop :=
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
    WeilHilbertSymbol.KPCoverKFiniteConstantTerm hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar

/-- Restrict the continued Borel formula to sections finite under the archimedean compact. -/
theorem kpCoverKFiniteConstantTerm_of_smoothConstantTerm
    (h : KPCoverSmoothConstantTermStatement.{u}) : KPCoverKFiniteConstantTermStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
    ω l hω hl f hf _
  exact h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar ω l hω hl f hf

end Langlands.KazhdanPatterson
