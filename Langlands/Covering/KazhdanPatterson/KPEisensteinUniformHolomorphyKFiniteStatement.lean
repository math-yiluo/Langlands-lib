import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# Uniform holomorphy for sections finite under the archimedean compact subgroup

The five properties of `KPEisensteinUniformHolomorphyProperties` are imposed here for
sections finite under the preimage of the standard archimedean compact subgroup. The
hypotheses on the given continuation and residue concern exactly those sections.
-/

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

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
  (ε : A →* ℂˣ)

/-- Uniform analytic properties of the continued Eisenstein series on the cover given by `D`, with
the lift `σ` of the rational points, in the adelic topology `D.adelicTopology`.

Let `ω` be a quasicharacter of `kpPowerCenterPreimage D c` extending `ε`, with real exponent `l`,
root characters `χ i j` (`i < j`) and their completed L-functions `Λ i j`, and let `Eis` and `U`
satisfy the chamber and meromorphy conditions on the set `S` of sections finite under the
archimedean compact preimage. The following hold for every `f ∈ S`.

1. for `ν ∈ U`, `Eis ν f` is continuous and left invariant under `σ(GL_r(K))`;
2. near every `ν₀ ∈ U`, `Eis · f` is locally uniformly holomorphic on `U`;
3. near every `ν₀`, `d(ν) · Eis ν f` is locally uniformly holomorphic on `U` for a function `d`
   analytic at `ν₀` and not identically zero near `ν₀`;
4. near every `ν₀` with `l + Re ν₀` in the closed positive chamber and off the hyperplanes
   `χ i j ‖·‖^{n(ν_i - ν_j)} = ‖·‖`, the product `∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · Eis ν f`
   is locally uniformly holomorphic at the points of `U` where every factor is analytic;
5. if `ω` is exceptional and `θ` is a residue of `Eis` at `0` on `S`, then near `0` the
   quotient `(∏_{i<j} Λ i j (n(ν_i - ν_j)))⁻¹ · Eis ν f` is locally uniformly holomorphic at the
   points of `U` where every factor is analytic. -/
def KPEisensteinUniformHolomorphyKFiniteProperties : Prop :=
  letI := D.adelicTopology
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ f ∈ S,
      (∀ ν ∈ U, Continuous (Eis ν f) ∧
        ∀ (γ : RationalGL K r) (g : D.cocycle.Extension), Eis ν f (σ γ * g) = Eis ν f g) ∧
      (∀ ν₀ ∈ U, IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀) ∧
      (∀ ν₀ : Fin r → ℂ, ∃ d : (Fin r → ℂ) → ℂ, AnalyticAt ℂ d ν₀ ∧ ¬ d =ᶠ[𝓝 ν₀] 0 ∧
        IsLocallyUniformHolomorphicAt (fun ν g => d ν * Eis ν f g) U ν₀) ∧
      (∀ ν₀ : Fin r → ℂ,
        (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
        (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
          ((χ i j).onIdeles x : ℂ) *
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ i - ν₀ j)) =
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
        IsLocallyUniformHolomorphicAt
          (fun ν g => (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * Eis ν f g)
          {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} ν₀) ∧
      (IsKPAdelicExceptionalCharacter D c ω →
        ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
          IsKPExceptionalResidue D S Λ Eis U θ →
        IsLocallyUniformHolomorphicAt
          (fun ν g => (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Eis ν f g)
          {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} 0)

end Properties

/-- Uniform analytic properties of the continued Eisenstein series of Kazhdan and Patterson
(Theorem II.1.3 and the residue of §II.1, p. 113, locally uniformly in the group variable), for
the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPEisensteinUniformHolomorphyKFiniteProperties`. -/
def KPEisensteinUniformHolomorphyKFiniteStatement : Prop :=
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
    KPEisensteinUniformHolomorphyKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
