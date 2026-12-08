import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement

/-!
# The fibre identity at an added place for the coefficient functions

This module states the local identity behind the one-place step of the coefficient functions of
Kazhdan and Patterson (*Metaplectic forms*, p. 119, as corrected on p. 419 of their *Corrections*).
For a large finite set `S` of places, a place `v ∉ S`, a coefficient function `c_{S ∪ {v}}` at
`S ∪ {v}` of the residue `θ`, a function `f ∈ 𝓕_*(ω')` that is a pure tensor spherical outside `S`
and `η ∈ H̃_𝔸(S)`, the sum over the fibre `H v \ H̃_v` of the projection
`H̃_{*,𝔸}(S ∪ {v}) \ H̃_𝔸(S ∪ {v}) → H̃_{*,𝔸}(S) \ H̃_𝔸(S)` above `η` satisfies
`∑_{u ∈ H v \ H̃_v} c_{S ∪ {v}}(η ι_v(u)) Λ_{S ∪ {v}}(η ι_v(u), f) = T_v c_{S ∪ {v}}(η) Λ_S(η, f)`,
where `ι_v = D.localEmbedding v` embeds the local cover at `v` in the adelic cover, `Λ_S` is the
Jacquet integral `kpPlaceSetWhittakerIntegral` over the unipotent elements of `G̃_𝔸(S)`, and
`T_v = kpWhittakerCorrection r {v}`. This is the identity
`∑_{η_v ∈ H*_v \ H̃_v} c_{S ∪ v}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = T_v c_{S ∪ v}(η × 1)` of the
*Corrections*, p. 419, multiplied by `Λ_S(η, f)`, once `Λ_{S ∪ {v}}(η ι_v(u), f)` is written as
`Λ_S(η, f)` times the local Jacquet integral at `v` of the spherical vector. The sum over each fibre
is taken over the representatives `Quotient.out`.

It defines

* `KPThetaWhittakerPlaceFibreProperties`: the fibre identity on the cover given by `D`, under the
  hypotheses of `KPThetaWhittakerCompatibilityProperties`;
* `KPThetaWhittakerPlaceFibreStatement`: the fibre identity on the number field cover of
  `KPThetaWhittakerStatement`, with the data of `KPThetaWhittakerCompatibilityStatement`.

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

section PlaceFibre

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
/-- The fibre identity at an added place (Kazhdan and Patterson, *Corrections*, p. 419): under the
hypotheses of `KPThetaWhittakerCompatibilityProperties`, there is a finite set `S₀` of places such
that for every finite `S ⊇ S₀`, every place `v ∉ S`, every coefficient function `c_{S ∪ {v}}` at
`S ∪ {v}`, every `f ∈ 𝓕_*(ω')` that is a pure tensor spherical outside `S` and every `η ∈ H̃_𝔸(S)`,
`∑_{u ∈ H v \ H̃_v} c_{S ∪ {v}}(η ι_v(u)) Λ_{S ∪ {v}}(η ι_v(u), f) = T_v c_{S ∪ {v}}(η) Λ_S(η, f)`,
the sum over the representatives `Quotient.out` of the right cosets of `H v` in the local torus
preimage `H̃_v`, with `ι_v = D.localEmbedding v` and `T_v = kpWhittakerCorrection r {v}`. The set
`S ∪ {v}` and the embedding `ι_v` are formed with classical decidable equality of places. -/
def KPThetaWhittakerPlaceFibreProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S → ∀ v ∉ S,
      ∀ cS' : D.cocycle.Extension → ℂ,
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ (insert v S) cS' →
      ∀ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        IsKPSphericalPureTensorOutside D S f →
      ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
        ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))),
          cS' (η * D.localEmbedding v (Quotient.out x).1) *
            (letI := D.adelicTopology;
             kpPlaceSetWhittakerIntegral
              (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
              (kpPlaceSetCover D (insert v S) : Set D.cocycle.Extension) f
              (η * D.localEmbedding v (Quotient.out x).1)) =
          kpWhittakerCorrection r {v} * cS' η *
            (letI := D.adelicTopology;
             kpPlaceSetWhittakerIntegral
              (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
              (kpPlaceSetCover D S : Set D.cocycle.Extension) f η)

end PlaceFibre

/-- The fibre identity `KPThetaWhittakerPlaceFibreProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the data and hypotheses of
`KPThetaWhittakerCompatibilityStatement`. -/
def KPThetaWhittakerPlaceFibreStatement : Prop :=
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
    KPThetaWhittakerPlaceFibreProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
