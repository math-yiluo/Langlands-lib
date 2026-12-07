import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# Reduction of the exceptional constant-term holomorphy to two statements

`KPExceptionalConstantTermHolomorphyStatement` asserts that, near an exceptional point `ω` of
Kazhdan and Patterson (§II.1, p. 114), the normalized constant term along the Borel subgroup of
the continued Eisenstein series is holomorphic, on a neighbourhood of `0` independent of the
point `g`. This module splits it into two statements and proves that together they imply it.

* `KPContinuedConstantTermMeromorphyStatement`: for every continuation `Eis` of the Eisenstein
  series with the defining properties of the target, with common open dense domain `U`, the
  constant term `ν ↦ borelConstantTerm (Eis ν f) g` is meromorphic on `U`. No exceptional
  hypothesis enters.
* `KPExceptionalFlatConstantTermHolomorphyStatement`: at an exceptional `ω`, for every section
  `f`, there is a neighbourhood `W` of `0` such that for every `g` some function `H` holomorphic
  on `W` agrees on `W ∩ V` with `C ν · ψ ν` for every meromorphic continuation `ψ` with domain
  `V` of the constant term `ν ↦ borelConstantTerm (E(·, F ν)) g` of the Eisenstein series of the
  flat family `F` through `f`, from the range of absolute convergence.

The first statement is analytic: it passes the continuation through the integral over
`N(K) \ N(𝔸)`. The second contains the computation of Kazhdan and Patterson: in the range of
absolute convergence the constant term is `∑_w I_w (F ν) g` (Proposition II.1.2), and after
multiplication by `C` the continuation of every term is holomorphic near `0`. Neither statement
is proved here.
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

/-- Meromorphy of the constant term of the continued Eisenstein series, on the cover given by `D`
with the lift `σ` of the rational points. For every quasicharacter `ω` of
`kpPowerCenterPreimage D c` extending `ε` with real exponent `λ`, let `Eis ν f` and the open set
`U` satisfy the defining properties of the continued Eisenstein series of
`KPExceptionalConstantTermHolomorphyProperties`: `Eis ν f = E(·, F ν)` for the flat family `F`
through `f` whenever `λ + Re ν` is dominant, and `ν ↦ Eis ν f g` is meromorphic on `U` for every
`f ∈ 𝓕₀(ω)` and every `g`. Then for every `f ∈ 𝓕₀(ω)` and every `g` the constant term
`ν ↦ borelConstantTerm (Eis ν f) g` along the Borel subgroup is meromorphic on the same `U`. The
constant term is taken along the unipotent lifts of `kpNumberFieldUnipotentLiftFamily`. -/
def KPContinuedConstantTermMeromorphyProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        letI := D.adelicTopology
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (Eis ν f) g) U

/-- Holomorphy near `0` of the normalized continued constant term of the flat Eisenstein family at
an exceptional point, on the cover given by `D` with the lift `σ` of the rational points. For
every exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`, with real
exponent `λ`, root characters `χ i j` and their completed L-functions `Λ i j`, let `C` be
holomorphic at `0` with `C ν = (∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹` for all `ν` near `0` at which
every `Λ i j` is analytic at `n(ν i - ν j)`. Then for every `f ∈ 𝓕₀(ω)` there is a neighbourhood
`W` of `0` such that for every `g` there is a function `H` holomorphic on `W` with the following
property. If `ψ` is meromorphic on `V` and agrees, at every `ν ∈ V` with `λ + Re ν` dominant,
with the constant term `borelConstantTerm (E(·, F ν)) g` of the Eisenstein series of the flat
family `F = flatBorelFamily p f` through `f`, then `C ν · ψ ν = H ν` for all `ν ∈ W ∩ V`. The
constant term is taken along the unipotent lifts of `kpNumberFieldUnipotentLiftFamily`. -/
def KPExceptionalFlatConstantTermHolomorphyProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      ∀ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 →
        (∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
          (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
          C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        letI := D.adelicTopology
        ∃ W ∈ 𝓝 (0 : Fin r → ℂ), ∀ g : D.cocycle.Extension,
          ∃ H : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ H W ∧
            ∀ (ψ : (Fin r → ℂ) → ℂ) (V : Set (Fin r → ℂ)),
              IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) ψ V →
              (∀ ν ∈ V, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
                ψ ν = borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                  (kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν))
                  g) →
              ∀ ν ∈ W ∩ V, C ν * ψ ν = H ν

/-- The two statements imply the holomorphy of the normalized constant term at the exceptional
points: apply the second statement to `ψ ν = borelConstantTerm (Eis ν f) g` on `V = U`, which is
meromorphic on `U` by the first, and which agrees with the constant term of `E(·, F ν)` on the
dominant range by the defining property of `Eis` for the flat family through `f`. -/
theorem kpExceptionalConstantTermHolomorphyProperties_of_flat
    (hMer : KPContinuedConstantTermMeromorphyProperties D c hOpen hπ hA σ hσ ε)
    (hFlat : KPExceptionalFlatConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε) :
    KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hU C hC hCν f hf
  obtain ⟨W, hW, hWg⟩ := hFlat ω l hω hl hexc χ hχ Λ hΛ C hC hCν f hf
  refine ⟨W, hW, fun g => ?_⟩
  obtain ⟨H, hH, hψ⟩ := hWg g
  refine ⟨H, hH, hψ _ U (hMer ω l hω hl Eis U hEis hU f hf g) ?_⟩
  intro ν _ hν
  rw [hEis ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f)]

end Properties

/-- Meromorphy of the constant term of the continued Eisenstein series, for the number field cover
of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPContinuedConstantTermMeromorphyProperties`. -/
def KPContinuedConstantTermMeromorphyStatement : Prop :=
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
    KPContinuedConstantTermMeromorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- Holomorphy near `0` of the normalized continued constant term of the flat Eisenstein family at
the exceptional points, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`,
and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every
injective character `ε : μ_n(K) →* ℂˣ`, the cover satisfies
`KPExceptionalFlatConstantTermHolomorphyProperties`. -/
def KPExceptionalFlatConstantTermHolomorphyStatement : Prop :=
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
    KPExceptionalFlatConstantTermHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- `KPContinuedConstantTermMeromorphyStatement` and
`KPExceptionalFlatConstantTermHolomorphyStatement` imply
`KPExceptionalConstantTermHolomorphyStatement`. -/
theorem kpExceptionalConstantTermHolomorphyStatement_of_flat
    (hMer : KPContinuedConstantTermMeromorphyStatement.{u})
    (hFlat : KPExceptionalFlatConstantTermHolomorphyStatement.{u}) :
    KPExceptionalConstantTermHolomorphyStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpExceptionalConstantTermHolomorphyProperties_of_flat _ c hOpen hπ _ _ _ ε
    (hMer K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hFlat K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
