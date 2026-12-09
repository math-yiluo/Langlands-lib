import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement

/-!
# Simple-root divisors and the cocycle relation of the normalized intertwining operators

This module states two properties of a family `N` of normalized intertwining operators of
Kazhdan and Patterson (*Metaplectic forms*, §I.2 and §II.1, pp. 111–113) for the Borel Eisenstein
series on the cover of `GL_r(𝔸_K)` (`IsKPNormalizedIntertwiningFamily`). Write `S(λ)` for the
strip `n⟨λ + Re ν, β⟩ > -1` (every positive root `β`) and `(bν)_k = ν_{b⁻¹ k}`.

* `KPNormalizedIntertwiningSimpleDivisorProperties`: for a simple root `α = (i, i + 1)` with root
  character `χ`, at every `ν ∈ S(λ)` with `χ ‖·‖^{n(νᵢ - ν_{i+1})} = 1`,
  `N s_α (F ν) = F ν`. This is the global form of the rank-one identity of Kazhdan and Patterson
  (Lemmas I.2.5 and I.6.2) on the divisor of the root.
* `KPNormalizedIntertwiningCocycleProperties`: for permutations `a`, `b` and `ν ∈ S(λ)` with
  `bν ∈ S(λ ∘ b⁻¹)`, the value `N b (F ν)` is the value at `bν` of the flat family through a
  section for the conjugate `ᵇω` of `ω`, and `N (a b) (F ν) = N a (N b (F ν))`. This is the
  cocycle relation of the normalized operators (Theorems I.2.6 and I.6.3 of Kazhdan and
  Patterson).

`KPNormalizedIntertwiningSimpleDivisorStatement` and `KPNormalizedIntertwiningCocycleStatement`
assert them for the Kazhdan–Patterson cover built from their Hilbert symbol. The statements are not
proved here. See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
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
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The normalized intertwining operator of a simple reflection on the divisor of its root, for
the cover given by `D` with the lift `σ` of the rational points. Let `μ` be an additive Haar
measure on `𝔸_K` with `meas(𝔸_K / K) = 1`, `N` a family satisfying
`IsKPNormalizedIntertwiningFamily` for `μ`, `ω` a quasicharacter of `kpPowerCenterPreimage D c`
extending `ε` with real exponent `λ`, `α = (i, i + 1)` a simple root, `χ` a Hecke character which
is the root character of `α`, `f ∈ 𝓕₀(ω)` and `F` the flat family through `f`. Then at every `ν`
in the strip `n⟨λ + Re ν, β⟩ > -1` (every positive root `β`) with `χ ‖·‖^{n(νᵢ - ν_{i+1})} = 1`,
`N s_α (F ν) = F ν`, `s_α` the transposition of `i` and `i + 1`. -/
def KPNormalizedIntertwiningSimpleDivisorProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
    IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ i j : Fin r, j.val = i.val + 1 →
  ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
  ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
    IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
  ∀ ν : Fin r → ℂ,
    (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
    (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) →
    N (Equiv.swap i j) (F ν) = F ν

/-- The cocycle relation of the normalized intertwining operators, for the cover given by `D` with
the lift `σ` of the rational points. Let `μ` be an additive Haar measure on `𝔸_K` with
`meas(𝔸_K / K) = 1`, `N` a family satisfying `IsKPNormalizedIntertwiningFamily` for `μ`, `ω` a
quasicharacter of `kpPowerCenterPreimage D c` extending `ε` with real exponent `λ`, `a` and `b`
permutations, `ω'` the conjugate of `ω` by the lift `σ(P_b)` of the permutation matrix of `b`
(`ω'(m) = ω(σ(P_b)⁻¹ m σ(P_b))`), `f ∈ 𝓕₀(ω)` and `F` the flat family through `f`. Let `ν` lie
in the strip `n⟨λ + Re ν, β⟩ > -1` (every positive root `β`) and `bν = (ν_{b⁻¹ k})_k` in the
strip of the exponent `λ ∘ b⁻¹`. Then `N b (F ν)` is the value at `bν` of the flat family
`flatBorelFamily` through some `f' ∈ 𝓕₀(ω')`, and `N (a b) (F ν) = N a (N b (F ν))`. -/
def KPNormalizedIntertwiningCocycleProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
    IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (a b : Equiv.Perm (Fin r)) (ω' : kpPowerCenterPreimage D c →* ℂˣ),
    IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω ω' →
  ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
  ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
    IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
  ∀ ν : Fin r → ℂ,
    (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
    (∀ k m : Fin r, k < m →
      (n : ℝ) * ((l (b⁻¹ m) + (ν (b⁻¹ m)).re) - (l (b⁻¹ k) + (ν (b⁻¹ k)).re)) < 1) →
    (∃ f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω',
      flatBorelFamily (kpNumberFieldAdelicProjection D) f' (fun k => ν (b⁻¹ k)) = N b (F ν)) ∧
    N (a * b) (F ν) = N a (N b (F ν))

end Properties

/-- The normalized intertwining operators of the simple reflections on the divisors of their
roots, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and
Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedIntertwiningSimpleDivisorProperties`. -/
def KPNormalizedIntertwiningSimpleDivisorStatement : Prop :=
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
    KPNormalizedIntertwiningSimpleDivisorProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- The cocycle relation of the normalized intertwining operators, for the number field cover of
`GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedIntertwiningCocycleProperties`. -/
def KPNormalizedIntertwiningCocycleStatement : Prop :=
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
    KPNormalizedIntertwiningCocycleProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
