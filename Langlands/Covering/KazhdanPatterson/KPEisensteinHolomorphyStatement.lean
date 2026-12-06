import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Analysis.Meromorphic.AnalyticSystems
import Langlands.Global.Factors.HeckeCompletedLFunction

/-!
# Holomorphy of the normalized Kazhdan–Patterson Eisenstein series

This module states the last assertion of Theorem II.1.3 of Kazhdan and Patterson for the number
field cover of `GL_r(𝔸_K)` built from their Hilbert symbol, with its rational splitting: for a
quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸`, the continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of a flat
family of sections, multiplied by the completed L-functions `L(‖·‖ (ω|·|^ν)_α^n)` of the positive
roots `α`, is holomorphic in `ν` near every point of the closed positive chamber `Ω₊` off the
hyperplanes `T_α = {(ω|·|^ν)_α^n = ‖·‖}`.

`IsKPRootPowerHeckeCharacter` describes the root characters `ω_α^n = ω ∘ H_α` of Kazhdan and
Patterson (§II.1, p. 110) without reference to a section of the cover.
`KPEisensteinHolomorphyProperties` formulates the assertion for a cover given by
restricted-product cocycle data with coefficients killed by `n`, for every function satisfying
the defining properties of the continued Eisenstein series; `KPEisensteinHolomorphyStatement`
asserts it for the Kazhdan–Patterson cover built from their Hilbert symbol. The statement is not
proved here.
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

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- `χ` is the root character `ω_α^n` of Kazhdan and Patterson for the root `α = (i, j)`: for every
idele `x`, `χ(x) = ω(m^n [m, m']^{n(n-1)/2})` for all lifts `m` of the diagonal matrix with `x` in
position `i` and `x⁻¹` in position `j`, and `m'` of the diagonal matrix with `-1` in position `i`,
where `[m, m'] = m m' m⁻¹ m'⁻¹`. The element `m^n [m, m']^{n(n-1)/2}` does not depend on the
lifts and lies over
`α^∨(x)^n = α^∨(xⁿ)`; for a cover whose cocycle on the diagonal torus is the torus pairing of
Kazhdan and Patterson it is the value `s(α^∨(xⁿ))` of the cocycle section, so that `χ = ω ∘ H_α`
in their notation. -/
def IsKPRootPowerHeckeCharacter (ω : kpPowerCenterPreimage D c →* ℂˣ) (i j : Fin r)
    (χ : HeckeCharacter K) : Prop :=
  ∀ (x : Ideles K) (m m' : D.cocycle.Extension),
    kpNumberFieldAdelicProjection D m =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
          (Pi.mulSingle i x * Pi.mulSingle j x⁻¹) →
    kpNumberFieldAdelicProjection D m' =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
          (Pi.mulSingle i (-1)) →
    ∀ hm : m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) ∈ kpPowerCenterPreimage D c,
      χ.onIdeles x = ω ⟨_, hm⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Holomorphy of the normalized Eisenstein series on the cover given by `D`, with the lift `σ` of
the rational points. For every quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`
with real exponent `λ`:

* every root character `ω_α^n`, `α = (i, j)` with `i < j`, is a Hecke character;
* let `χ i j` be these root characters, `Λ i j` their completed L-functions, and let `Eis ν f`
  and the open set `U` satisfy the defining properties of the continued Eisenstein series: where
  `λ + Re ν - ρ` lies in the open dominant Weyl chamber, `Eis ν f` is the Eisenstein series
  `kpEisensteinSeries D σ (F ν)` of the flat family `F` through `f ∈ 𝓕₀(ω)`, and for every
  `f ∈ 𝓕₀(ω)` and every `g` the function `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
  `U`. Let `f ∈ 𝓕₀(ω)`, `g` in the cover, and `ν₀` with `λ + Re ν₀` in the closed dominant chamber
  (`Ω₊`) and `χ i j ‖·‖^{n(ν₀ i - ν₀ j)} ≠ ‖·‖` for all `i < j` (off the `T_α`). Then there are a
  neighbourhood `W` of `ν₀` and a holomorphic function `h` on `W` with
  `h ν = ∏_{i<j} Λ i j (1 + n(ν i - ν j)) · Eis ν f g` at every `ν ∈ W ∩ U` at which every `Λ i j`
  is analytic at `1 + n(ν i - ν j)`. -/
def KPEisensteinHolomorphyProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    (∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ) ∧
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
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ (g : D.cocycle.Extension)
        (ν₀ : Fin r → ℂ),
        (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
        (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
          ((χ i j).onIdeles x : ℂ) *
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ i - ν₀ j)) =
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
        ∃ W ∈ 𝓝 ν₀, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
          ∀ ν ∈ W ∩ U,
            (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) →
            (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * Eis ν f g = h ν

end Properties

/-- Holomorphy of the normalized Eisenstein series of Kazhdan and Patterson (Theorem II.1.3, last
assertion), for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and
Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective
character `ε : μ_n(K) →* ℂˣ` (the embedding of the coefficients fixed by Kazhdan and Patterson,
§II.1), the cover satisfies `KPEisensteinHolomorphyProperties`. -/
def KPEisensteinHolomorphyStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPEisensteinHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
