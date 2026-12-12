import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# Continued Borel expansion for compact-finite sections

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

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Compact-finite companion of `KPContinuedConstantTermProperties`. -/
def KPContinuedConstantTermKFiniteProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ S,
        letI := D.adelicTopology
        ∃ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ ∧
        ∃ (Mw : Equiv.Perm (Fin r) → (Fin r → ℂ) → D.cocycle.Extension → ℂ)
          (DM : Set (Fin r → ℂ)),
          (∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension),
            IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw w ν g) DM) ∧
          (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
            ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
              IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
              ∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) (t : Fin r → Ideles K),
                IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
                borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                    μ w (F ν) g =
                  borelHeightCharacter (fun i => ν (w⁻¹ i)) t * Mw w ν g) ∧
          (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
            (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
              (Eis ν f) g) U) ∧
          ∀ ν ∈ U ∩ DM, ∀ g : D.cocycle.Extension,
            borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (Eis ν f) g =
              ∑ w : Equiv.Perm (Fin r),
                flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w ν) (fun i => ν (w⁻¹ i)) g

end Properties

/-- Compact-finite companion of `KPContinuedConstantTermStatement`. -/
def KPContinuedConstantTermKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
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
    KPContinuedConstantTermKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
