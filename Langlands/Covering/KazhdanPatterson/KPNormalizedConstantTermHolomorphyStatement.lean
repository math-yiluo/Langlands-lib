import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# Holomorphy of the normalized constant term of the Kazhdan–Patterson Eisenstein series

This module states the analytic core of the last assertion of Theorem II.1.3 of Kazhdan and
Patterson: for a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸`, the constant term along the Borel subgroup
of the continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of a flat family of sections, multiplied by
the completed L-functions `L(‖·‖ (ω|·|^ν)_α^n)` of the positive roots `α`, is holomorphic in `ν`
near every point of the closed positive chamber `Ω₊` off the hyperplanes
`T_α = {(ω|·|^ν)_α^n = ‖·‖}`, uniformly in `g`.

`KPNormalizedConstantTermHolomorphyProperties` formulates this for a cover given by
restricted-product cocycle data with coefficients killed by `n`, with the data of
`KPEisensteinHolomorphyProperties`; `KPNormalizedConstantTermHolomorphyStatement` asserts it for
the Kazhdan–Patterson cover built from their Hilbert symbol. The statement is not proved here. See
the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Holomorphy of the normalized constant term of the continued Eisenstein series on the cover
given by `D`, with the lift `σ` of the rational points. For every quasicharacter `ω` of
`kpPowerCenterPreimage D c` extending `ε` with real exponent `λ`: let `χ i j` be Hecke characters
which are the root characters `ω_α^n`, `α = (i, j)` with `i < j`, let `Λ i j` be their completed
L-functions, and let `Eis ν f` and the open set `U` satisfy the defining properties of the
continued Eisenstein series, as in `KPEisensteinHolomorphyProperties`. Let `f ∈ 𝓕₀(ω)` and `ν₀`
with `λ + Re ν₀` in the closed dominant chamber (`Ω₊`) and `χ i j ‖·‖^{n(ν₀ i - ν₀ j)} ≠ ‖·‖` for
all `i < j` (off the `T_α`). Then there is a neighbourhood `W` of `ν₀` such that for every `g` in
the cover there is a function `h` holomorphic on `W` with
`h ν = ∏_{i<j} Λ i j (1 + n(ν i - ν j)) · (borelConstantTerm (Eis ν f)) g` at every `ν ∈ W ∩ U`
at which every `Λ i j` is analytic at `1 + n(ν i - ν j)`. The constant term is taken along the
Borel subgroup with the unipotent lifts of `kpNumberFieldUnipotentLiftFamily`. -/
def KPNormalizedConstantTermHolomorphyProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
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
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ ν₀ : Fin r → ℂ,
        (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
        (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
          ((χ i j).onIdeles x : ℂ) *
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ i - ν₀ j)) =
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
        letI := D.adelicTopology
        ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
          DifferentiableOn ℂ h W ∧
          ∀ ν ∈ W ∩ U,
            (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) →
            (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
              borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (Eis ν f) g = h ν

end Properties

/-- Holomorphy of the normalized constant term of the Eisenstein series of Kazhdan and Patterson,
for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPNormalizedConstantTermHolomorphyProperties`. The
data are those of `KPEisensteinHolomorphyStatement`. -/
def KPNormalizedConstantTermHolomorphyStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPNormalizedConstantTermHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
