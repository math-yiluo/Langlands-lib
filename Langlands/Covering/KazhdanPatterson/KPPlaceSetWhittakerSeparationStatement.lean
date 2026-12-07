import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# The separation of the cosets `H̃_{*,𝔸}(S) η` by the Jacquet integrals over `G̃_𝔸(S)`

This module states the global form of Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*,
§I.3, p. 74) at the places of a large finite set `S`, for the number field cover of `GL_r(𝔸_K)`
built from their Hilbert symbol: for every `η ∈ H̃_𝔸(S)` some pure tensor `f ∈ 𝓕_*(ω')` spherical
outside `S`, coming from some `f₀ ∈ 𝓕₀(ω)`, has a nonzero Jacquet integral `Λ_S(η, f)`
(`kpPlaceSetWhittakerIntegral` over `G̃_𝔸(S)`), and the Jacquet integrals `Λ_S(η', f_ν)` of its
flat family `f_ν = flatBorelFamily … f ν` vanish at every `η' ∈ H̃_𝔸(S)` outside `H̃_{*,𝔸}(S) η`.

It defines

* `IsKPSphericalPureTensorOutside D S f`: `f` is a pure tensor spherical outside `S`, the
  condition on the test functions of `IsKPThetaWhittakerCoefficientAt`;
* `KPPlaceSetWhittakerSeparationProperties` and `KPPlaceSetWhittakerSeparationStatement`, the
  separation on a restricted product cover and on the cover of `KPThetaWhittakerStatement`.

The statement is not proved here.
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

/-- `f` is a pure tensor spherical outside `S`, as in `IsKPThetaWhittakerCoefficientAt`: there are
functions `F v` on the local covers, equal to `1` on the lifted levels at the places `v ∉ S`, with
`f(x) = ∏_v F v (x_v)` for the image `x` in the adelic cover of every restricted family, and `f` is
right invariant under the lift `D.liftedLevelAway S` of `∏_{v ∉ S} K_v^*`. -/
def IsKPSphericalPureTensorOutside (S : Finset (KTheory.NumberFieldPlace K))
    (f : D.cocycle.Extension → ℂ) : Prop :=
  (∃ F : ∀ v, (D.localCocycle v).Extension → ℂ,
      (∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1) ∧
      ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v)) ∧
    ∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)), ∀ g : D.cocycle.Extension,
      f (g * y) = f g

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The separation of the cosets `H̃_{*,𝔸}(S) η` by the Jacquet integrals over `G̃_𝔸(S)`
(Lemma I.3.1 of Kazhdan and Patterson, p. 74, at the places of `S`). Let `ω` be a quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter`, `H` a family of local maximal commutative subgroups
as in `IsKPLocalMaximalAbelianFamily`, `ω'` a quasicharacter of `H̃_{*,𝔸}` as in
`IsKPStarCharacter`, and `ψ` a nontrivial continuous character of `𝔸_K` trivial on `K`. There is a
finite set `S₀` of places such that for every finite `S ⊇ S₀` and every `η ∈ H̃_𝔸(S)` there are
`f₀ ∈ 𝓕₀(ω)` and a pure tensor `f ∈ 𝓕_*(ω')` spherical outside `S` with `f₀(g) = ∑_t f(σ(t) g)`,
such that `Λ_S(η, f) ≠ 0` and `Λ_S(η', f_ν) = 0` for every `ν ∈ ℂʳ` and every `η' ∈ H̃_𝔸(S)`
outside `H̃_{*,𝔸}(S) η`, `f_ν` the flat family through `f`. -/
def KPPlaceSetWhittakerSeparationProperties : Prop :=
  ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S →
      ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
      ∃ f₀ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∃ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        (∀ g : D.cocycle.Extension,
          f₀ g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
            f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) ∧
        IsKPSphericalPureTensorOutside D S f ∧
        (letI := D.adelicTopology;
          kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
            (kpPlaceSetCover D S : Set D.cocycle.Extension) f η) ≠ 0 ∧
        ∀ η' ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
          (∀ h ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S, η' ≠ h * η) →
          ∀ ν : Fin r → ℂ,
            (letI := D.adelicTopology;
              kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
                (kpPlaceSetCover D S : Set D.cocycle.Extension)
                (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) η') = 0

end Properties

/-- The separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`,
`KPPlaceSetWhittakerSeparationProperties`, on the number field cover of `KPThetaWhittakerStatement`,
with the same data and hypotheses. -/
def KPPlaceSetWhittakerSeparationStatement : Prop :=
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
    KPPlaceSetWhittakerSeparationProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
