import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneStatement
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement

/-! # Spherical residues with a fixed archimedean factor

Two assertions isolating the archimedean and finite parts of the argument for the
factorization of the exceptional Whittaker coefficient over totally imaginary fields.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

/-- On products of a finite element and an element supported at infinity, the
section factors with prescribed second factor `a`. Both preimages include the kernel. -/
def HasKPInfiniteFactor {K : Type u} [Field K] [NumberField K] {n m : ℕ} [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) m) (rootsOfUnity n K))
    (a f : D.cocycle.Extension → ℂ) : Prop :=
  ∃ b : kpFiniteAdelicCover D → ℂ, ∀ (g : kpFiniteAdelicCover D) (z : D.cocycle.Extension),
    (∀ v : HeightOneSpectrum (𝓞 K), D.placeCoordinate (.inl v) z = 1) →
    f (g.val * z) = b g * a z

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- One archimedean factor suffices to realize all finite restrictions of
Whittaker coefficients after translation at infinity and by the level away from `S`. -/
def KPThetaWhittakerInfiniteFactorProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K,
      (∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ,
      (∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin (r + 1) → ℂ)),
      (∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
    let F := kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω
    let V := Submodule.span ℂ (θ '' (F : Set _))
    let L := (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))
    ∀ (ψ : AddChar (Adeles K) Circle), Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    let W := (letI := (D₀).adelicTopology
              borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
                (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) ψ)
    ∃ a : (D₀).cocycle.Extension → ℂ,
      ∀ φ ∈ V, (∀ k ∈ L, ∀ x, φ (x * k) = φ x) →
        ∀ e : (D₀).cocycle.Extension,
          (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
          (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
            (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e ∈
              adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
                (r + 1) (.inl v)) →
          ∃ f ∈ F, HasKPInfiniteFactor D₀ a f ∧ (∀ k ∈ L, ∀ x, f (x * k) = f x) ∧
            ∀ h ∈ kpFiniteAdelicCover D₀, W φ (h * e) = W (θ f) h

/-- The residues of spherical sections with prescribed archimedean factor
lie in the image of a single intertwiner from the exceptional factors at `S`. -/
def KPThetaFixedInfiniteFactorImageProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K,
      (∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ,
      (∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin (r + 1) → ℂ)),
      (∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
    let F := kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω
    let V := Submodule.span ℂ (θ '' (F : Set _))
    let L := (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))
    ∀ (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (a : (D₀).cocycle.Extension → ℂ),
    ∃ T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
      (∀ y, T y ∈ V) ∧
        (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
          (y : KPRealizationTensorSpace R),
          T (kpRealizationTensorRep R v g y) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) ∧
      ∀ f ∈ F, HasKPInfiniteFactor D₀ a f → (∀ k ∈ L, ∀ x, f (x * k) = f x) →
        θ f ∈ LinearMap.range T

end Properties

/-- Replacement of the infinite factor over a totally imaginary field. -/
def KPThetaWhittakerInfiniteFactorStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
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
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaWhittakerInfiniteFactorProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

/-- The finite image for a fixed infinite factor over a totally imaginary field. -/
def KPThetaFixedInfiniteFactorImageStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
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
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaFixedInfiniteFactorImageProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end Langlands.KazhdanPatterson
