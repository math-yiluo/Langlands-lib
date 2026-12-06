import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# Holomorphy of the normalized constant term at an exceptional point

Let `ω` be exceptional in the sense of Kazhdan and Patterson (§II.1, p. 113), with root characters
`χ i j` and their completed L-functions `Λ i j`, and let `Eis ν f` be the continued Eisenstein
series, characterized as in `KPExceptionalResidueProperties`. Let `C` be holomorphic at `0` and
agree near `0` with the normalizing factor `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹` wherever every factor
is holomorphic. This module states that, for every section `f`, there is a neighbourhood `W` of
`0`, independent of `g`, such that for every `g` the normalized constant term
`C ν · borelConstantTerm (Eis ν f) g` along the Borel subgroup agrees on `W ∩ U` with a function
of `ν` holomorphic on `W`.

By Proposition II.1.2 of Kazhdan and Patterson, in the range of absolute convergence the constant
term is the sum over the Weyl group of the intertwining integrals `I_w f`. Their unramified factors
are ratios of partial L-functions of the root characters, and the remaining local factors converge
absolutely near the exceptional point. After multiplication by `C`, every term is holomorphic near
`0`. `KPExceptionalConstantTermHolomorphyStatement` asserts this for the cover of Kazhdan and
Patterson. It is not proved here.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Holomorphy of the normalized constant term at the exceptional points, on the cover given by
`D`, with the lift `σ` of the rational points. For every exceptional quasicharacter `ω` of
`kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, root characters `χ i j` and
their completed L-functions `Λ i j`, let `Eis ν f` and the open set `U` satisfy the defining
properties of the continued Eisenstein series, as in `KPExceptionalResidueProperties`. Let `C` be
holomorphic at `0` with `C ν = (∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹` for all `ν` near `0` at which
every `Λ i j` is analytic at `n(ν i - ν j)`. Then for every `f ∈ 𝓕₀(ω)` there is a neighbourhood
`W` of `0` such that for every `g` the function `ν ↦ C ν · borelConstantTerm (Eis ν f) g` agrees
on `W ∩ U` with a function holomorphic on `W`. The constant term is taken along the unipotent lifts
of `kpNumberFieldUnipotentLiftFamily`. -/
def KPExceptionalConstantTermHolomorphyProperties : Prop :=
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
      ∀ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 →
        (∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
          (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
          C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        letI := D.adelicTopology
        ∃ W ∈ 𝓝 (0 : Fin r → ℂ), ∀ g : D.cocycle.Extension,
          ∃ H : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ H W ∧
            ∀ ν ∈ W ∩ U,
              C ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (Eis ν f) g = H ν

end Properties

/-- Holomorphy of the normalized constant term at the exceptional points of Kazhdan and
Patterson, for the number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPExceptionalConstantTermHolomorphyProperties`. -/
def KPExceptionalConstantTermHolomorphyStatement : Prop :=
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
    KPExceptionalConstantTermHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
