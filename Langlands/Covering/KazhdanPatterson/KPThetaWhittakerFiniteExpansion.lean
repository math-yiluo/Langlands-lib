import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-!
# The finite expansions of the Whittaker coefficients of the exceptional residues

This module states the two steps of the proof of Theorem II.2.2 of Kazhdan and Patterson
(*Metaplectic forms*, §II.2, pp. 118–120), with the factor `T(S)` of their Corrections (1985),
whose limit formula is `KPThetaWhittakerStatement`. In the notation of that module, for a finite
set `S` of places, `G̃_𝔸(S) = kpPlaceSetCover D S`, `H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ G̃_𝔸(S)`,
`H̃_{*,𝔸}(S) = kpAdelicLocalProduct D H ⊓ G̃_𝔸(S)`, `Λ_S = kpPlaceSetWhittakerIntegral` over
`G̃_𝔸(S)` and `T(S) = kpWhittakerCorrection r S`.

It defines

* `IsKPThetaWhittakerCoefficientAt`: `c_S` is a coefficient function at `S` (p. 119), a function
  vanishing off `H̃_𝔸(S)`, transforming under `H̃_{*,𝔸}(S)` by `(ω' δ_B^{1/2})⁻¹`, with
  `W(θ f₀) = ∑_η c_S(η) Λ_S(η, f)` for the pure tensors `f` spherical outside `S` (local factors
  `1` on the lifted levels outside `S`, and `f` right invariant under `D.liftedLevelAway S`);
* `KPThetaWhittakerExpansionProperties` and `KPThetaWhittakerExpansionStatement`: coefficient
  functions exist at every finite `S` containing a fixed finite set `S₀` (p. 119);
* `KPThetaWhittakerCompatibilityProperties` and `KPThetaWhittakerCompatibilityStatement`:
  `c_S(η) T(S) = c_{S'}(η) T(S')` on `H̃_𝔸(S)` for `S₀ ⊆ S ⊆ S'` (pp. 119–120, as corrected).

The `…Properties` forms have the data and hypotheses of `KPThetaWhittakerProperties`; the
`…Statement` forms assert them on the number field cover with the quantifiers of
`KPThetaWhittakerStatement`. The statements are not proved here.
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

section Expansion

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

/-- `c_S` is a coefficient function of Kazhdan and Patterson (p. 119) at the finite set `S` of
places for the residue `θ`: it vanishes off `H̃_𝔸(S)`, it satisfies
`c_S(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c_S(η)` for `h ∈ H̃_{*,𝔸}(S)` and `η ∈ H̃_𝔸(S)`, and for every
`f₀ ∈ 𝓕₀(ω)` and every pure tensor `f ∈ 𝓕_*(ω')` spherical outside `S` with
`f₀(g) = ∑_t f(σ(t) g)` the Whittaker coefficient of `θ(f₀)` is
`∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_S(η) Λ_S(η, f)`. Here `f` is spherical outside `S` when its local
factors are `1` on the lifted levels `K_v^*` at the places `v ∉ S` and `f` is right invariant
under the lift `D.liftedLevelAway S` of `∏_{v ∉ S} K_v^*`. For `f ≠ 0` this makes every local
factor at `v ∉ S` right `K_v^*`-invariant with value `1` at the identity, like the vector `v_{0,v}`
of p. 119. -/
def IsKPThetaWhittakerCoefficientAt (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (S : Finset (KTheory.NumberFieldPlace K)) (cS : D.cocycle.Extension → ℂ) : Prop :=
  (∀ η : D.cocycle.Extension, η ∉ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S → cS η = 0) ∧
  (∀ (h : kpAdelicLocalProduct D H) (η : D.cocycle.Extension),
      (h : D.cocycle.Extension) ∈ kpPlaceSetCover D S →
      η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S →
      cS (h * η) =
        ((ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨h, hB h.2⟩ : ℂ))⁻¹ *
          cS η) ∧
  ∀ f₀ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
  ∀ f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
    (∀ g : D.cocycle.Extension,
      f₀ g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) →
    (∃ F : ∀ v, (D.localCocycle v).Extension → ℂ,
      (∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1) ∧
      ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v)) →
    (∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)), ∀ g : D.cocycle.Extension,
      f (g * y) = f g) →
    (letI := D.adelicTopology;
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (θ f₀) 1) =
      ∑ᶠ q : Quotient (QuotientGroup.rightRel
          ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
            (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))),
        cS (Quotient.out q).1 *
          (letI := D.adelicTopology;
           kpPlaceSetWhittakerIntegral
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
            (kpPlaceSetCover D S : Set D.cocycle.Extension) f
            (Quotient.out q).1)

/-- The finite expansion of Kazhdan and Patterson (p. 119): under the hypotheses of
`KPThetaWhittakerProperties`, for every finite set `S` of places containing a fixed finite set
`S₀` there is a coefficient function at `S`. -/
def KPThetaWhittakerExpansionProperties : Prop :=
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
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S →
      ∃ cS : D.cocycle.Extension → ℂ,
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S cS

/-- The compatibility of the coefficient functions in `S` (Kazhdan and Patterson, pp. 119–120, with
the factor of the Corrections): under the hypotheses of `KPThetaWhittakerProperties`, there is a
finite set `S₀` of places such that for `S₀ ⊆ S ⊆ S'` and coefficient functions `c_S` at `S`
and `c_{S'}` at `S'`, `c_S(η) T(S) = c_{S'}(η) T(S')` for every `η ∈ H̃_𝔸(S)`. -/
def KPThetaWhittakerCompatibilityProperties : Prop :=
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
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S S', S₀ ⊆ S → S ⊆ S' →
      ∀ cS cS' : D.cocycle.Extension → ℂ,
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S cS →
        IsKPThetaWhittakerCoefficientAt D c hOpen hπ hA σ hσ μ ω θ H hB ω' ψ S' cS' →
        ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
          cS η * kpWhittakerCorrection r S = cS' η * kpWhittakerCorrection r S'

end Expansion

/-- The finite expansion `KPThetaWhittakerExpansionProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the same data and hypotheses. -/
def KPThetaWhittakerExpansionStatement : Prop :=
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
    KPThetaWhittakerExpansionProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

/-- The compatibility `KPThetaWhittakerCompatibilityProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the same data and hypotheses. -/
def KPThetaWhittakerCompatibilityStatement : Prop :=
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
    KPThetaWhittakerCompatibilityProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
