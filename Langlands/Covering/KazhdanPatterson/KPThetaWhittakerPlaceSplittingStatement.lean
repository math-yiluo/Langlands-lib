import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreStatement
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral

/-!
# The splitting of the Jacquet integral at an added place

This module states the factorization of the adelic Jacquet integral `Λ_S` at one place, the step of
Kazhdan and Patterson (*Metaplectic forms*, p. 119) that writes `Λ_{S ∪ {v}}(η ι_v(u), f)` as
`Λ_S(η, f)` times the local Jacquet integral at `v` of the normalized spherical vector. For a large
finite set `S` of places, a place `v ∉ S`, a Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1`, a
function `f ∈ 𝓕_*(ω')` that is a pure tensor spherical outside `S`, `η ∈ H̃_𝔸(S)` and an element `u`
of the local cover at `v`,
`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) J_v(u)`,
where `Λ_S = kpPlaceSetWhittakerIntegral` over the unipotent elements of `G̃_𝔸(S)`, `ι_v =
D.localEmbedding v`, and `J_v = kpLocalJacquetIntegral` for the character `ψ_v = ψ ∘ kpAdeleSingle v`,
the measure `μ_v` and the spherical vector `kpLocalSphericalVector` of the local character
`kpLocalSphericalCharacter` of `ω'`.

The identity is expected for `KPThetaWhittakerPlaceSplittingStatement`, the number field cover with
an injective central character `ε` and a covolume-one Haar measure `μ` on `𝔸_K`; the general
property `KPThetaWhittakerPlaceSplittingProperties` allows any `ε` and any measure `μ`, and the
argument below does not apply to it. On the number field cover the identity comes from the product
decomposition `𝔸_K = 𝔸_K^v × K_v` of the domain of integration, on which the Haar measure `μ` is
the product of a Haar measure on `𝔸_K^v` and `μ_v`, together with the factorization
`f(x) = ∏_w F_w(x_w)` of a pure tensor. The set `{Y | ñ(Y) ∈ G̃_𝔸(S)}` restricts the coordinates at
`v` to `𝒪_v`, where the integrand at `v` is `1` when `v` is a tame place at which `ψ` is unramified
and the inducing character is unramified, and `μ_v(𝒪_v) = 1`; the set `{Y | ñ(Y) ∈ G̃_𝔸(S ∪ {v})}`
leaves them free, giving `J_v(u)`. For `f ≠ 0` the local factor of `f` at `v` is the spherical
vector by `kpNumberField_eq_kpLocalSphericalVector_of_pureTensor`, which needs the injectivity of
`ε` (the genuineness of `f`) and supplies the centralizer condition of the Hilbert-symbol cover. The
identity holds for Bochner's integral whether or not the integrals converge, since the integral of
a product of functions of independent variables is the product of the integrals.

It defines

* `KPThetaWhittakerPlaceSplittingProperties`: the splitting on the cover given by `D`;
* `KPThetaWhittakerPlaceSplittingStatement`: the splitting on the number field cover of
  `KPThetaWhittakerStatement`, with the data of `KPThetaWhittakerPlaceFibreStatement`.

Together with `KPThetaWhittakerPlaceCorrectionStatement` it gives the fibre identity
`KPThetaWhittakerPlaceFibreStatement` (`kpThetaWhittakerPlaceFibreStatement_of_splitting`). The
statement is not proved here.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v w

section PlaceSplitting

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
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))


open Classical in
/-- The splitting of the Jacquet integral at an added place (Kazhdan and Patterson, *Metaplectic
forms*, p. 119): let `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter`, `H`
a family of local maximal commutative subgroups as in `IsKPLocalMaximalAbelianFamily`, `ω'` a
quasicharacter of `H̃_{*,𝔸}` as in `IsKPStarCharacter` and `ψ` a nontrivial continuous character of
`𝔸_K` trivial on `K`. There is a finite set `S₀` of places such that for every finite `S ⊇ S₀`, every
place `v ∉ S`, every Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1`, every `f ∈ 𝓕_*(ω')` that is a
pure tensor spherical outside `S`, every `η ∈ H̃_𝔸(S)` and every `u` in the local cover at `v`,
`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) J_v(u)`, with `ι_v = D.localEmbedding v` and `J_v` the local
Jacquet integral `kpLocalJacquetIntegral` of the spherical vector
`kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)` for the character
`ψ ∘ kpAdeleSingle v` and the measure `μ_v`. The set `S ∪ {v}` is formed with classical decidable
equality of places. The property is expected only with the hypotheses that
`KPThetaWhittakerPlaceSplittingStatement` adds: the Hilbert-symbol cover, an injective `ε` and a
covolume-one Haar measure `μ`. -/
def KPThetaWhittakerPlaceSplittingProperties : Prop :=
  ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S → ∀ v ∉ S,
      ∀ μv : @Measure (placeCompletion K v) (borel (placeCompletion K v)), IsKPPlaceHaar v μv →
      ∀ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        IsKPSphericalPureTensorOutside D S f →
      ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S, ∀ u : (D.localCocycle v).Extension,
        (letI := D.adelicTopology;
         kpPlaceSetWhittakerIntegral
          (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (kpPlaceSetCover D (insert v S) : Set D.cocycle.Extension) f
          (η * D.localEmbedding v u)) =
          (letI := D.adelicTopology;
           kpPlaceSetWhittakerIntegral
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
            (kpPlaceSetCover D S : Set D.cocycle.Extension) f η) *
            kpLocalJacquetIntegral D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v))
              (kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)) u

end PlaceSplitting

/-- The splitting `KPThetaWhittakerPlaceSplittingProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the data and hypotheses of
`KPThetaWhittakerPlaceFibreStatement`. -/
def KPThetaWhittakerPlaceSplittingStatement : Prop :=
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
    KPThetaWhittakerPlaceSplittingProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
