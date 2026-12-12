import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# Continuation of the Kazhdan–Patterson series for archimedean compact-finite sections

This version of the first part of Kazhdan–Patterson, Theorem II.1.3, restricts the section
quantifiers of `KPEisensteinContinuationProperties` to vectors finite under the inverse image
of the standard archimedean compact subgroup. It requires the same finiteness of the values of
the continued normalized intertwining operators on the common regular domain.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open scoped Manifold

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
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The chamber formulas, common domain of meromorphy, transformation of sections, Eisenstein
functional equation and full intertwining cocycle on archimedean compact-finite sections. -/
def KPEisensteinContinuationKFiniteProperties : Prop :=
  let S := fun ω : kpPowerCenterPreimage D c →* ℂˣ =>
    {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
  ∃ (Eis : (kpPowerCenterPreimage D c →* ℂˣ) → (Fin r → ℂ) → (D.cocycle.Extension → ℂ) →
        D.cocycle.Extension → ℂ)
    (Mw : Equiv.Perm (Fin r) → (kpPowerCenterPreimage D c →* ℂˣ) → (Fin r → ℂ) →
        (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : (kpPowerCenterPreimage D c →* ℂˣ) → Set (Fin r → ℂ)),
    ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ω ν f = kpEisensteinSeries D σ (F ν) ∧
            ∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  w (F ν) g =
                borelHeightCharacter (fun i => ν (w⁻¹ i)) t * Mw w ω ν f g) ∧
      (∀ f ∈ S ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ω ν f g) (U ω) ∧
          ∀ w : Equiv.Perm (Fin r),
            IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw w ω ν f g) (U ω)) ∧
      (∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage D c →* ℂˣ),
        IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
        ∀ f ∈ S ω,
          (∀ ν ∈ U ω, Mw w ω ν f ∈ S ω₁) ∧
          ∀ ν ∈ U ω, (fun i => ν (w⁻¹ i)) ∈ U ω₁ →
            Eis ω ν f = Eis ω₁ (fun i => ν (w⁻¹ i)) (Mw w ω ν f) ∧
              ∀ w' : Equiv.Perm (Fin r),
                Mw (w' * w) ω ν f = Mw w' ω₁ (fun i => ν (w⁻¹ i)) (Mw w ω ν f))

end Properties

/-- The archimedean compact-finite form of the first part of Kazhdan–Patterson, Theorem II.1.3,
for the Hilbert-symbol cover with its rational splitting and a covolume-one measure. -/
def KPEisensteinContinuationKFiniteStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPEisensteinContinuationKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
