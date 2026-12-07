import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# The holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families

This module states, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson (*Metaplectic forms*, §II.1), that for every `f` of the space `𝓕_*(ω')` of
p. 109 and every `η ∈ H̃_𝔸(S)` the Jacquet integral `Λ_S(η, f_ν)` (`kpPlaceSetWhittakerIntegral`
over `G̃_𝔸(S)`) of the flat family `f_ν = flatBorelFamily … f ν` is a holomorphic function of
`ν ∈ ℂʳ` on the set where the real exponent `λ + Re ν` of `f_ν` is strictly decreasing. This is the
range of absolute convergence of the local Jacquet integrals (p. 74 for a non-archimedean field).

It defines `KPPlaceSetWhittakerHolomorphyProperties` and `KPPlaceSetWhittakerHolomorphyStatement`,
the assertion on a restricted product cover and on the cover of `KPThetaWhittakerStatement`. The
statement is not proved here.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families (Kazhdan and
Patterson, p. 74, where the local integrals converge for dominant characters). Let `ω` be a
quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter` with real exponent `λ`, `H` a
family of local maximal commutative subgroups as in `IsKPLocalMaximalAbelianFamily`, `ω'` a
quasicharacter of `H̃_{*,𝔸}` as in `IsKPStarCharacter`, and `ψ` a nontrivial continuous character
of `𝔸_K` trivial on `K`. There is a finite set `S₀` of places such that for every finite `S ⊇ S₀`,
every `f ∈ 𝓕_*(ω')` and every `η ∈ H̃_𝔸(S)`, `ν ↦ Λ_S(η, f_ν)` is holomorphic on the set of `ν`
for which `λ + Re ν` is strictly decreasing (`λ i + Re ν i > λ j + Re ν j` for `j = i + 1`),
`f_ν` the flat family through `f`. -/
def KPPlaceSetWhittakerHolomorphyProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S →
      ∀ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
      ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
        DifferentiableOn ℂ
          (fun ν : Fin r → ℂ => letI := D.adelicTopology;
            kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
              (kpPlaceSetCover D S : Set D.cocycle.Extension)
              (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) η)
          {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re}

end Properties

/-- The holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families,
`KPPlaceSetWhittakerHolomorphyProperties`, on the number field cover of `KPThetaWhittakerStatement`,
with the same data and hypotheses. -/
def KPPlaceSetWhittakerHolomorphyStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPPlaceSetWhittakerHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
