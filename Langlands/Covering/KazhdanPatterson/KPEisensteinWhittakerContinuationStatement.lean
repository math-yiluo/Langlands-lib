import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement

/-!
# Continuation and residue of the Whittaker coefficients of the Eisenstein series

This module states the first and the third assertions of Theorem II.2.3 of Kazhdan and Patterson
(§II.2, pp. 120–121) for the number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol,
with its rational splitting. Let `Ψ*(ω, f) = ∫_{N(K) \ N(𝔸_K)} E(n, ω, f) ψ̄(n) dn` be the Whittaker
coefficient of the Eisenstein series and `Ψ(ω, f) = ∏_{α > 0} L(‖·‖ ω^n_α) Ψ*(ω, f)`.

* `Ψ` continues to a meromorphic function of `ω`, and its singularities in the closed positive
  chamber lie on the hyperplanes `ω^n_α = ‖·‖`.
* At an exceptional `ω₀`, `Ψ(ω, f) (∏_{α > 0} L(ω^n_α))⁻¹` tends to `a` times the Whittaker
  coefficient of the residue `θ(·, f)` as `ω → ω₀`, where `a > 0` is the limit of
  `∏_{α > 0} L(‖·‖ ω^n_α)`.

The functional equations `Ψ(ω, f) = Ψ(ʷω, I''_w f)` (the second assertion) are not stated.

`KPEisensteinWhittakerContinuationProperties` states both assertions for every restricted product
cover with finite coefficients and a lift `σ` of the rational points, and
`KPEisensteinWhittakerContinuationStatement` for the cover of Kazhdan and Patterson. The statement
is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold Topology NNReal

attribute [local instance] trivialCoefficientAction

universe u v w

section Properties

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
  (ε : A →* ℂˣ)

/-- The first and the third assertions of Theorem II.2.3 of Kazhdan and Patterson on the cover
given by `D`, with the lift `σ` of the rational points.

Let `ω` be a quasicharacter of `kpPowerCenterPreimage D c` extending `ε`, with real exponent `l`,
root characters `χ i j` and their completed L-functions `Λ i j`, let `Eis` and `U` satisfy the
defining properties of the continued Eisenstein series as in `KPEisensteinHolomorphyProperties`,
let `ψ` be a nontrivial continuous character of `𝔸_K` trivial on `K`, and let `f ∈ 𝓕₀(ω)`. Write
`W(φ) = borelWhittakerCoefficient … ψ φ 1` for the Whittaker coefficient at `1`.

1. `ν ↦ W(Eis ν f)` is meromorphic on `U`; and for every `ν₀` with `l + Re ν₀` in the closed
   positive chamber and off the hyperplanes `χ i j ‖·‖^{n(ν_i - ν_j)} = ‖·‖`, the function
   `∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · W(Eis ν f)` agrees near `ν₀`, at the points of `U` where
   these factors are analytic, with a holomorphic function.
2. If `ω` is exceptional and `θ` is a residue of `Eis` at `0` on `𝓕₀(ω)`, then there is a real
   number `a > 0` such that, as `ν → 0` through the points of `U` where every `Λ i j` is analytic
   at `n(ν_i - ν_j)` and at `1 + n(ν_i - ν_j)`, `∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` tends to `a`
   and `(∏_{i<j} Λ i j (n(ν_i - ν_j)))⁻¹ · ∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · W(Eis ν f)` tends
   to `a · W(θ f)`. -/
def KPEisensteinWhittakerContinuationProperties : Prop :=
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
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun ν => letI := D.adelicTopology;
            borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
              (Eis ν f) 1) U ∧
        ∀ ν₀ : Fin r → ℂ,
          (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
          (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
            ((χ i j).onIdeles x : ℂ) *
                (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ i - ν₀ j)) =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
          ∃ W ∈ 𝓝 ν₀, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
            ∀ ν ∈ W ∩ U,
              (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) →
              (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                  Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
                (letI := D.adelicTopology;
                  borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
                    (Eis ν f) 1) = h ν) ∧
      (IsKPAdelicExceptionalCharacter D c ω →
        ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
          IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        ∃ a : ℝ, 0 < a ∧
          Tendsto
            (fun ν : Fin r → ℂ =>
              ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
            (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
              AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
                AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
            (𝓝 (a : ℂ)) ∧
          Tendsto
            (fun ν : Fin r → ℂ =>
              (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                  Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
                ((∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                    Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
                  (letI := D.adelicTopology;
                    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                      ψ (Eis ν f) 1)))
            (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
              AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
                AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
            (𝓝 ((a : ℂ) *
              (letI := D.adelicTopology;
                borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
                  (θ f) 1))))

end Properties

/-- The first and the third assertions of Theorem II.2.3 of Kazhdan and Patterson (§II.2,
pp. 120–121), for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan
and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective
character `ε : μ_n(K) →* ℂˣ` (the embedding of the coefficients fixed by Kazhdan and Patterson,
§II.1), the cover satisfies `KPEisensteinWhittakerContinuationProperties`. -/
def KPEisensteinWhittakerContinuationStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ),
    Function.Injective ε →
    KPEisensteinWhittakerContinuationProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
