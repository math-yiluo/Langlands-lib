import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-! # Intertwining cocycle for compact-finite Kazhdan–Patterson sections -/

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
local notation "𝓕ₖ" => kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ
  (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
  (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection 𝒟
local notation "ℬ" =>
  kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮 ℬ haar w

/-- For each compact-finite section, the continued operator for `w' * w` equals the continuation
for `w'` at parameter `wν` applied to the section `M₁ ν` obtained by the continuation for `w`.
The equality holds on the common domain, with one domain `DQ` for the continuation for `w'`
on all compact-finite sections of the conjugate character (Bernstein–Lapid, Theorem 2.3 (5)). -/
def KPCoverKFiniteIntertwiningCocycle : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ w' : Equiv.Perm (Fin r),
    ∀ f ∈ 𝓕ₖ ω,
    ∀ (M₁ : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (D₁ : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁) →
      (∀ ν ∈ D₁, M₁ ν ∈ 𝓕ₖ ω₁) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M₁ →
    ∀ (M₂ : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (D₂ : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₂ ν g) D₂) →
      IsKPIntertwiningContinuation 𝒫 (ℐ (w' * w)) (w' * w) f M₂ →
    ∀ (MQ : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (DQ : Set (Fin r → ℂ)),
      (∀ h ∈ 𝓕ₖ ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => MQ h ν g) DQ) →
      (∀ h ∈ 𝓕ₖ ω₁, IsKPIntertwiningContinuation 𝒫 (ℐ w') w' h (MQ h)) →
    ∀ ν ∈ D₁ ∩ D₂, kpWeylParameter w ν ∈ DQ →
      M₂ ν = MQ (M₁ ν) (kpWeylParameter w ν)

end WeilHilbertSymbol

/-- The intertwining cocycle for compact-finite sections of the adelic Kazhdan–Patterson cover,
for the data of `KPCoverSmoothSectionsStatement`. -/
def KPCoverKFiniteIntertwiningCocycleStatement : Prop :=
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
    WeilHilbertSymbol.KPCoverKFiniteIntertwiningCocycle hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ
      haar

end Langlands.KazhdanPatterson
