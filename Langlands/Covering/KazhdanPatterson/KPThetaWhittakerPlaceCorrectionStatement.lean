import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreStatement
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral

/-!
# The Corrections identity for the coefficient functions at an added place

This module states the identity of Kazhdan and Patterson (*Corrections to "Metaplectic forms"*,
p. 419) relating the coefficient function `c_{S ∪ {v}}` on a fibre above `η` to its value at `η`:
`∑_{η_v ∈ H*_v \ H̃_v} c_{S ∪ v}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = T_v c_{S ∪ v}(η × 1)`.
Here `⟨λ_{η_v}, v_{0,v}⟩` is the local Jacquet integral `J_v(η_v) = kpLocalJacquetIntegral` of the
normalized spherical vector `v_{0,v} = kpLocalSphericalVector D hA v (H v)
(kpLocalSphericalCharacter D H hB ω' v)` at `η_v`, for the character `ψ_v = ψ ∘ kpAdeleSingle v`
and a Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1`, and
`T_v = kpWhittakerCorrection r {v} = ∏_{k=1}^{r-1} (1 + q_v⁻¹ + ⋯ + q_v^{-k})` at a finite
place. The sum runs over the representatives `Quotient.out` of the right cosets of `H v` in the
local torus preimage `H̃_v`, as in `KPThetaWhittakerPlaceFibreStatement`.

In Kazhdan and Patterson the identity is the value on the spherical vector of a Whittaker functional
of the local exceptional representation, written through the coefficients `c(η × η_v)`: the
relations `(*)` of p. 119 satisfied by the coefficient functions of the residue `θ` make
`η_v ↦ c_{S ∪ v}(η × η_v)` the coefficients of such a functional, and the local computation of
Theorem I.4.2 (pp. 85–90) evaluates it on `v_{0,v}`, with the factor `T_v` of the *Corrections*.

It defines

* `KPThetaWhittakerPlaceCorrectionProperties`: the identity on the cover given by `D`, under the
  hypotheses of `KPThetaWhittakerPlaceFibreProperties`;
* `KPThetaWhittakerPlaceCorrectionStatement`: the identity on the number field cover of
  `KPThetaWhittakerStatement`, with the data of `KPThetaWhittakerPlaceFibreStatement`.

With `KPThetaWhittakerPlaceSplittingStatement` it gives the fibre identity
`KPThetaWhittakerPlaceFibreStatement` (`kpThetaWhittakerPlaceFibreStatement_of_splitting`). The
statement is not proved here.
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

section PlaceCorrection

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
/-- The Corrections identity at an added place (Kazhdan and Patterson, *Corrections*, p. 419):
under the hypotheses of `KPThetaWhittakerPlaceFibreProperties`, there is a finite set `S₀` of places
such that for every finite `S ⊇ S₀`, every place `v ∉ S`, every coefficient function
`c_{S ∪ {v}}` at `S ∪ {v}`, every Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1` and every
`η ∈ H̃_𝔸(S)`, `∑_{u ∈ H v \ H̃_v} c_{S ∪ {v}}(η ι_v(u)) J_v(u) = T_v c_{S ∪ {v}}(η)`, the sum over
the representatives `Quotient.out` of the right cosets of `H v` in the local torus preimage `H̃_v`,
with `ι_v = D.localEmbedding v`, `J_v` the local Jacquet integral `kpLocalJacquetIntegral` of the
spherical vector `kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)` for the
character `ψ ∘ kpAdeleSingle v` and the measure `μ_v`, and `T_v = kpWhittakerCorrection r {v}`. The
set `S ∪ {v}` and the embedding `ι_v` are formed with classical decidable equality of places. -/
def KPThetaWhittakerPlaceCorrectionProperties : Prop :=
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
        ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))),
          cS' (η * D.localEmbedding v (Quotient.out x).1) *
            kpLocalJacquetIntegral D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v))
              (kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v))
              (Quotient.out x).1 =
          kpWhittakerCorrection r {v} * cS' η

end PlaceCorrection

/-- The Corrections identity `KPThetaWhittakerPlaceCorrectionProperties` on the number field cover
of `KPThetaWhittakerStatement`, with the data and hypotheses of
`KPThetaWhittakerPlaceFibreStatement`. -/
def KPThetaWhittakerPlaceCorrectionStatement : Prop :=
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
    KPThetaWhittakerPlaceCorrectionProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
