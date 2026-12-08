import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# The normalized intertwining coefficients of Kazhdan and Patterson

This module states two properties of the normalized global intertwining operators
`⊗_v I''_{w,v}` of Kazhdan and Patterson (*Metaplectic forms*, §II.1, pp. 111–113) for the Borel
Eisenstein series on the cover of `GL_r(𝔸_K)`. Write `χ_α` for the root characters of the
positive roots `α = (i, j)`, `i < j`, `Λ_α` and `Λ'_α` for the completed L-functions of `χ_α` and
of `χ_α⁻¹`, `z_α(ν) = n(νᵢ - νⱼ)` and `N(w) = {(i, j) : i < j, w j < w i}`.

* `KPNormalizedIntertwiningCoefficientProperties`: the continued intertwining integral
  `M(w, ν) f` is `∏_{α ∈ N(w)} Λ'_α(1 - z_α) / Λ_α(1 + z_α)` times a function `h` of `ν`
  holomorphic on the strip `n⟨λ + Re ν, β⟩ > -1` (all positive `β`). This is the factorization
  `I_w = ∏ L(‖·‖ ω_α^{-n}) / L(‖·‖ ω_α^n) ⊗_v I''_{w,v}` of Kazhdan and Patterson (p. 112) with the
  holomorphy of the local normalized operators.
* `KPNormalizedCoefficientDivisorProperties`: on the divisor `ω_α^n = 1` of a positive root `α`
  in that strip, the normalized coefficients of `w` and `w s_α` agree after weighting by the
  height characters, `s_α` the transposition of `i` and `j`. This is the identity
  `I''_{w s_α} = I''_w` on the divisor behind the cancellation of residues on p. 113.

`KPNormalizedIntertwiningCoefficientStatement` and `KPNormalizedCoefficientDivisorStatement`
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

/-- The normalized intertwining coefficients, for the cover given by `D` with the lift `σ` of the
rational points. Let `μ` be an additive Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1`, `ω` a
quasicharacter of `kpPowerCenterPreimage D c` extending `ε` with real exponent `λ`, `χ i j`
(`i < j`) Hecke characters which are its root characters, `Λ i j` and `Λ' i j` completed
L-functions of `χ i j` and of `(χ i j)⁻¹`, `w` a permutation and `f ∈ 𝓕₀(ω)`. Let `M` be a
continuation of `M(w, ν) f` (meromorphic with domain of holomorphy `DM` for every `g`, and equal
to the intertwining integral divided by the height character where `λ + Re ν - ρ` lies in the
open dominant chamber). Then for every `g` there is a function `h` holomorphic on the strip
`n⟨λ + Re ν, β⟩ > -1` (every positive root `β`) with
`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) h ν`
at every `ν ∈ DM` in the strip at which these values of the `Λ_α` and `Λ'_α` are analytic. -/
def KPNormalizedIntertwiningCoefficientProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ Λ' : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      (∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) →
    ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∀ (M : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) DM) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                w (F ν) g =
              borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M ν g) →
    ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
      DifferentiableOn ℂ h {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} ∧
      ∀ ν ∈ DM, (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
        (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν g =
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν

/-- The normalized intertwining coefficients of `w` and `w s_α` on the divisor `ω_α^n = 1`, for
the cover given by `D` with the lift `σ` of the rational points. Let `μ`, `ω`, `λ`, `χ`, `Λ`,
`Λ'` be as in `KPNormalizedIntertwiningCoefficientProperties`, `α = (i, j)` with `i < j`,
`s = Equiv.swap i j`, `w` a permutation and `f ∈ 𝓕₀(ω)`. Let `M₁` and `M₂` be continuations of
`M(w, ν) f` and `M(w s, ν) f`, `g` a point with Iwasawa diagonal `t`, and `h₁`, `h₂` functions
holomorphic on the strip `n⟨λ + Re ν, β⟩ > -1` that are normalized coefficients of `M₁` and `M₂`
at `g` in the sense of `KPNormalizedIntertwiningCoefficientProperties`. Then at every `ν` in the
strip with `χ_α ‖·‖^{n(νᵢ - νⱼ)} = 1`, `‖t‖^{wν} h₁(ν) = ‖t‖^{w s ν} h₂(ν)`. -/
def KPNormalizedCoefficientDivisorProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ Λ' : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      (∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) →
    ∀ i j : Fin r, i < j →
    ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∀ (M₁ M₂ : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (D₁ D₂ : Set (Fin r → ℂ)),
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁) →
      (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₂ ν g) D₂) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                w (F ν) g =
              borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M₁ ν g) →
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                (w * Equiv.swap i j) (F ν) g =
              borelHeightCharacter (fun k => ν ((w * Equiv.swap i j)⁻¹ k)) t * M₂ ν g) →
    ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
    ∀ h₁ h₂ : (Fin r → ℂ) → ℂ,
      DifferentiableOn ℂ h₁ {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} →
      DifferentiableOn ℂ h₂ {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} →
      (∀ ν ∈ D₁, (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
        (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₁ ν g =
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₁ ν) →
      (∀ ν ∈ D₂, (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
        (∀ p ∈ Finset.univ.filter
            (fun p : Fin r × Fin r => p.1 < p.2 ∧ (w * Equiv.swap i j) p.2 <
              (w * Equiv.swap i j) p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
        (∏ p ∈ Finset.univ.filter
            (fun p : Fin r × Fin r => p.1 < p.2 ∧ (w * Equiv.swap i j) p.2 <
              (w * Equiv.swap i j) p.1),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M₂ ν g =
          (∏ p ∈ Finset.univ.filter
            (fun p : Fin r × Fin r => p.1 < p.2 ∧ (w * Equiv.swap i j) p.2 <
              (w * Equiv.swap i j) p.1),
            Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h₂ ν) →
    ∀ ν : Fin r → ℂ,
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
      (∀ x : Ideles K, ((χ i j).onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) →
      borelHeightCharacter (fun k => ν (w⁻¹ k)) t * h₁ ν =
        borelHeightCharacter (fun k => ν ((w * Equiv.swap i j)⁻¹ k)) t * h₂ ν

end Properties

/-- The normalized intertwining coefficients of Kazhdan and Patterson, for the number field cover
of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedIntertwiningCoefficientProperties`. -/
def KPNormalizedIntertwiningCoefficientStatement : Prop :=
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
    KPNormalizedIntertwiningCoefficientProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- The normalized intertwining coefficients of Kazhdan and Patterson on the divisors
`ω_α^n = 1`, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan
and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective
character `ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedCoefficientDivisorProperties`. -/
def KPNormalizedCoefficientDivisorStatement : Prop :=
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
    KPNormalizedCoefficientDivisorProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
