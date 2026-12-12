import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# Normalized intertwining and divisor pairing for compact-finite sections

Restrict each section quantifier to sections whose right translates by the full preimage
of the standard archimedean compact subgroup span a finite-dimensional complex vector space.
The ambient function spaces are unchanged.
-/

namespace Langlands.KazhdanPatterson

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Compact-finite companion of `KPNormalizedIntertwiningHolomorphyProperties`. -/
def KPNormalizedIntertwiningHolomorphyKFiniteProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ S,
    ∀ (M : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) DM) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                w (F ν) g =
              borelHeightCharacter (fun i => ν (w⁻¹ i)) t * M ν g) →
    ∀ ν₀ : Fin r → ℂ, (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
      ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
        DifferentiableOn ℂ h W ∧
        ∀ ν ∈ W ∩ DM,
          (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) ∧
              AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2))) →
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν g =
            (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
              Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * h ν

/-- Compact-finite companion of `KPIntertwiningDivisorPairingProperties`. -/
def KPIntertwiningDivisorPairingKFiniteProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ i j : Fin r, i < j → ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ S,
    ∀ (M₁ M₂ : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (D₁ D₂ : Set (Fin r → ℂ)),
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁) →
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₂ ν g) D₂) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                w (F ν) g =
              borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M₁ ν g) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                (w * Equiv.swap i j) (F ν) g =
              borelHeightCharacter (fun k => ν ((w * Equiv.swap i j)⁻¹ k)) t * M₂ ν g) →
    ∀ ν₁ : Fin r → ℂ,
      (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₁ i - ν₁ j)) = 1) →
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν₁ m).re) - (l k + (ν₁ k).re)) < 1) →
    ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
    ∀ c₁ c₂ : (Fin r → ℂ) → ℂ, AnalyticAt ℂ c₁ ν₁ → AnalyticAt ℂ c₂ ν₁ →
      (∀ᶠ ν in 𝓝 ν₁, ν ∈ D₁ → M₁ ν g = c₁ ν) → (∀ᶠ ν in 𝓝 ν₁, ν ∈ D₂ → M₂ ν g = c₂ ν) →
      borelHeightCharacter (fun k => ν₁ (w⁻¹ k)) t * c₁ ν₁ +
          borelHeightCharacter (fun k => ν₁ ((w * Equiv.swap i j)⁻¹ k)) t * c₂ ν₁ = 0

end Properties

/-- Compact-finite companion of `KPNormalizedIntertwiningHolomorphyStatement`. -/
def KPNormalizedIntertwiningHolomorphyKFiniteStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPNormalizedIntertwiningHolomorphyKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- Compact-finite companion of `KPIntertwiningDivisorPairingStatement`. -/
def KPIntertwiningDivisorPairingKFiniteStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPIntertwiningDivisorPairingKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
