import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Analysis.Meromorphic.AnalyticSystems

/-!
# Meromorphic continuation and functional equations of the Kazhdan–Patterson Eisenstein series

This module states the first part of Theorem II.1.3 of Kazhdan and Patterson for the number field
cover of `GL_r(𝔸_K)` built from their Hilbert symbol, with its rational splitting: the Eisenstein
series `E(g, ω|·|^ν, f_ν)` of a flat family of sections `f_ν` and the intertwining integrals
`I_w f_ν` continue meromorphically in `ν ∈ ℂʳ`, with a polar set for each `ω` common to all
sections, the continued operators `I_w` map sections for `ω` to sections for the conjugate
character `ʷω`, and

`E(g, ω, f) = E(g, ʷω, I_w f)`,   `I_{w' w} = I_{w'} I_w`

at every parameter where the continuations involved are regular.

`KPEisensteinContinuationProperties` formulates these assertions for a cover given by
restricted-product cocycle data with coefficients killed by `n`;
`KPEisensteinContinuationStatement` asserts them for the Kazhdan–Patterson cover built from their
Hilbert symbol. The statement is not proved here.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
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

/-- Meromorphic continuation and functional equations of the Eisenstein series on the cover given
by `D`, with the lift `σ` of the rational points and the measure `μ` on `𝔸_K`. There are functions
`Eis ω ν f` (the continued Eisenstein series `g ↦ E(g, ω|·|^ν, f_ν)` of the flat family `f_ν`
through `f`), `Mw w ω ν f` (the continued intertwining integral `I_w f_ν`, divided by the height
character of `wν`) and open dense sets `U ω ⊆ ℂʳ` such that, for every quasicharacter `ω` of
`kpPowerCenterPreimage D c` (the subgroup `H̃_{n,𝔸} Z̃_𝔸` of Kazhdan and Patterson when `D` is
their cover with parameter `c`) extending `ε` with real exponent `λ`:

* where `λ + Re ν - ρ` lies in the open dominant Weyl chamber, `Eis ω ν f` is the Eisenstein
  series `kpEisensteinSeries D σ (F ν)` of the flat family `F` through `f`, and
  `I_w (F ν) g = ‖t‖^{wν} Mw w ω ν f g` for the diagonal `t` of an Iwasawa factorization of the
  image of `g`, where `(wν)ᵢ = ν (w⁻¹ i)`;
* for every `f ∈ 𝓕₀(ω)`, every `g` and every `w`, the functions `ν ↦ Eis ω ν f g` and
  `ν ↦ Mw w ω ν f g` are meromorphic with domain of holomorphy `U ω`, one set for all sections;
* for every permutation `w` and the conjugate character `ω₁ = ʷω` by `σ(P_w)`, and every
  `f ∈ 𝓕₀(ω)`: `Mw w ω ν f ∈ 𝓕₀(ω₁)` for `ν ∈ U ω`, and for `ν ∈ U ω` with `wν ∈ U ω₁` the
  functional equation `Eis ω ν f = Eis ω₁ (wν) (Mw w ω ν f)` and the cocycle relation
  `Mw (w' * w) ω ν f = Mw w' ω₁ (wν) (Mw w ω ν f)` for every `w'` hold. -/
def KPEisensteinContinuationProperties : Prop :=
  ∃ (Eis : (kpPowerCenterPreimage D c →* ℂˣ) → (Fin r → ℂ) → (D.cocycle.Extension → ℂ) →
        D.cocycle.Extension → ℂ)
    (Mw : Equiv.Perm (Fin r) → (kpPowerCenterPreimage D c →* ℂˣ) → (Fin r → ℂ) →
        (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : (kpPowerCenterPreimage D c →* ℂˣ) → Set (Fin r → ℂ)),
    ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ω ν f = kpEisensteinSeries D σ (F ν) ∧
            ∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  w (F ν) g =
                borelHeightCharacter (fun i => ν (w⁻¹ i)) t * Mw w ω ν f g) ∧
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ω ν f g) (U ω) ∧
          ∀ w : Equiv.Perm (Fin r),
            IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw w ω ν f g) (U ω)) ∧
      (∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage D c →* ℂˣ),
        IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (∀ ν ∈ U ω, Mw w ω ν f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω₁) ∧
          ∀ ν ∈ U ω, (fun i => ν (w⁻¹ i)) ∈ U ω₁ →
            Eis ω ν f = Eis ω₁ (fun i => ν (w⁻¹ i)) (Mw w ω ν f) ∧
              ∀ w' : Equiv.Perm (Fin r),
                Mw (w' * w) ω ν f = Mw w' ω₁ (fun i => ν (w⁻¹ i)) (Mw w ω ν f))

end Properties

/-- Meromorphic continuation and functional equations of the Eisenstein series of Kazhdan and
Patterson (Theorem II.1.3, first part), for the number field cover of `GL_r(𝔸_K)` built from the
Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ` (the embedding of the coefficients fixed by Kazhdan and Patterson, §II.1) and
every additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`, the cover satisfies
`KPEisensteinContinuationProperties`. -/
def KPEisensteinContinuationStatement : Prop :=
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
    KPEisensteinContinuationProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
