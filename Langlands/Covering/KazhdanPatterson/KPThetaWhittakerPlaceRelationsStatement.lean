import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement

/-!
# The relations `(*)` of the coefficient functions at an added place

Kazhdan and Patterson (*Metaplectic forms*, §II.2, pp. 118–119) compose the map from the restricted
tensor product of the local principal series `V(ω'_v)` to the sections, the residue map
`f₀ ↦ θ(f₀)` and the global Whittaker functional, and observe on p. 118 that this Whittaker
functional factors through the long intertwining operator `I_{w₀}` (compare Theorem II.2.1, stated
globally in `KPExceptionalGlobalKernelStatement`). On p. 119 they deduce relations `(*)` for the
coefficient functions `c_S` of its expansion at every nonarchimedean place `v ∈ S`: with the
components away from `v` fixed, the local function `η_v ↦ c_S(η × η_v)` gives a functional
`∑_{η_v} c_S(η × η_v) λ_{η_v}` on the local principal series at `v` that vanishes on the kernel of
the local long intertwining operator. On p. 119 the relations are written through the coefficients
`T(s, ·, η, η')` of the simple-reflection intertwining operators of §I.3; given the transformation
law of `c_S`, Theorem I.2.9(d) and §I.3, p. 76, make them equivalent to the vanishing on the kernel
of `I_{w₀}`, the form in which the coefficients enter the descent of §I.4, p. 85, and Theorem I.4.2,
p. 87. Here they are stated in that form at an added place, for the set `S ∪ {v}`.

This module states the relations for the coefficient functions at `S ∪ {v}` of
`IsKPThetaWhittakerCoefficientAt`, in the notation of `KPLocalExceptionalSphericalWhittakerStatement`:
for a large finite set `S` of places, a place `v ∉ S`, a coefficient function `c'` at `S ∪ {v}`, a
Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1` and `η ∈ H̃_𝔸(S)`, the function
`u ↦ c'(η ι_v(u))` on the local cover at `v` satisfies `IsKPLocalLongKernelCoefficient` for the
local character `kpLocalSphericalCharacter D H hB ω' v` and the character `ψ ∘ kpAdeleSingle v`.
It defines

* `KPThetaWhittakerPlaceRelationsProperties`: the relations on the cover given by `D`, under the
  hypotheses of `KPThetaWhittakerPlaceCorrectionProperties`;
* `KPThetaWhittakerPlaceRelationsStatement`: the relations on the number field cover of
  `KPThetaWhittakerStatement`, with the data of `KPThetaWhittakerPlaceCorrectionStatement`.

The statement is not proved here.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u v w

section PlaceRelations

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
/-- The relations `(*)` of Kazhdan and Patterson (p. 119) at an added place: under the hypotheses of
`KPThetaWhittakerPlaceCorrectionProperties`, there is a finite set `S₀` of places such that for
every finite `S ⊇ S₀`, every place `v ∉ S`, every coefficient function `c_{S ∪ {v}}` at `S ∪ {v}`,
every Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1` and every `η ∈ H̃_𝔸(S)`, the function
`u ↦ c_{S ∪ {v}}(η ι_v(u))` on the local cover at `v` satisfies `IsKPLocalLongKernelCoefficient`:
its functional `φ ↦ ∑_{u ∈ H v \ H̃_v} c_{S ∪ {v}}(η ι_v(u)) J_v(φ)(u)` vanishes on every
function `φ` induced from `χ_v = kpLocalSphericalCharacter D H hB ω' v` on which the long
intertwining integral vanishes. Here `ι_v = D.localEmbedding v` and `J_v` is the local Jacquet
integral `kpLocalJacquetIntegral` for the character `ψ ∘ kpAdeleSingle v` and the measure `μ_v`.
The set `S ∪ {v}` is formed with classical decidable equality of places. -/
def KPThetaWhittakerPlaceRelationsProperties : Prop :=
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
      ∀ μv : @Measure (placeCompletion K v) (borel (placeCompletion K v)), IsKPPlaceHaar v μv →
      ∀ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S,
        IsKPLocalLongKernelCoefficient D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v)) (H v)
          (kpLocalSphericalCharacter D H hB ω' v) fun u => cS' (η * D.localEmbedding v u)

end PlaceRelations

/-- The relations `KPThetaWhittakerPlaceRelationsProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the data and hypotheses of
`KPThetaWhittakerPlaceCorrectionStatement`. -/
def KPThetaWhittakerPlaceRelationsStatement : Prop :=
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
    KPThetaWhittakerPlaceRelationsProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
