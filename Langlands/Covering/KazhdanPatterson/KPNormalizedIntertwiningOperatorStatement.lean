import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement

/-!
# The normalized intertwining operators of Kazhdan and Patterson

This module states two properties of the normalized global intertwining operators
`N(w) = ⊗_v I''_{w,v}` of Kazhdan and Patterson (*Metaplectic forms*, §II.1, pp. 111–113) for the
Borel Eisenstein series on the cover of `GL_r(𝔸_K)`, formulated for an operator family
`N : Sym(r) → (functions on the cover) → (functions on the cover)`. Write `χ_α` for the root
characters of the positive roots `α = (i, j)`, `i < j`, `Λ_α` and `Λ'_α` for the completed
L-functions of `χ_α` and of `χ_α⁻¹`, `z_α(ν) = n(νᵢ - νⱼ)` and `N(w) = {(i, j) : i < j, w j < w i}`.

* `IsKPNormalizedIntertwiningFamily μ N`: for every flat family `F` through `f ∈ 𝓕₀(ω)`, the
  intertwining integral satisfies `(∏_{α ∈ N(w)} Λ_α(1 + z_α)) I_w(F ν) =
  (∏_{α ∈ N(w)} Λ'_α(1 - z_α)) N w (F ν)` where `λ + Re ν - ρ` is dominant, and `N w (F ν) g` is
  holomorphic in `ν` on the strip `n⟨λ + Re ν, β⟩ > -1` (all positive `β`). This is the
  factorization `I_w = ∏ L(‖·‖ ω_α^{-n}) / L(‖·‖ ω_α^n) ⊗_v I''_{w,v}` of Kazhdan and Patterson
  (p. 112) with the holomorphy of the local normalized operators.
* `KPNormalizedIntertwiningExistenceProperties`: such a family exists for every Haar measure of
  covolume one.
* `KPNormalizedIntertwiningDivisorProperties`: for every such family, on the divisor
  `χ_α ‖·‖^{z_α} = 1` of a positive root `α` in that strip, `N (w s_α) (F ν) = N w (F ν)`,
  `s_α` the transposition of `i` and `j`. This is the identity `I''_{w s_α} = I''_w` on the
  divisor behind the cancellation of residues on p. 113.

`KPNormalizedIntertwiningExistenceStatement` and `KPNormalizedIntertwiningDivisorStatement` assert
the last two for the Kazhdan–Patterson cover built from their Hilbert symbol. The statements are
not proved here. See the paired Markdown.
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

/-- `N` is a family of normalized intertwining operators, for the cover given by `D` with the lift
`σ` of the rational points and the additive Haar measure `μ` on `𝔸_K`. Let `ω` be a
quasicharacter of `kpPowerCenterPreimage D c` extending `ε` with real exponent `λ`, `χ i j`
(`i < j`) Hecke characters which are its root characters, `Λ i j` and `Λ' i j` completed
L-functions of `χ i j` and of `(χ i j)⁻¹`, `w` a permutation, `f ∈ 𝓕₀(ω)`, `F` the flat family
through `f` and `g` a point of the cover. Then `ν ↦ N w (F ν) g` is holomorphic on the strip
`n⟨λ + Re ν, β⟩ > -1` (every positive root `β`), and wherever `λ + Re ν - ρ` lies in the open
dominant chamber and the values `Λ_α(1 + z_α(ν))`, `Λ'_α(1 - z_α(ν))`, `α ∈ N(w)`, are analytic,
`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) I_w(F ν)(g) = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) N w (F ν) g`,
where `I_w` is the intertwining integral `borelIntertwiningIntegral` for the measure `μ`. -/
def IsKPNormalizedIntertwiningFamily (μ : @Measure (Adeles K) (borel (Adeles K)))
    (N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ) : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ Λ' : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      (∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) →
    ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
      IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
    ∀ g : D.cocycle.Extension,
      DifferentiableOn ℂ (fun ν => N w (F ν) g) {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} ∧
      ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
        letI := D.adelicTopology
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
              w (F ν) g =
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * N w (F ν) g

/-- Existence of the normalized intertwining operators, for the cover given by `D` with the lift
`σ` of the rational points: for every additive Haar measure `μ` on `𝔸_K` with
`meas(𝔸_K / K) = 1` there is a family `N` satisfying `IsKPNormalizedIntertwiningFamily`. -/
def KPNormalizedIntertwiningExistenceProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
    ∃ N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N

/-- The normalized intertwining operators of `w` and `w s_α` on the divisor of a positive root
`α`, for the cover given by `D` with the lift `σ` of the rational points. Let `μ` be an additive
Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1`, `N` a family satisfying
`IsKPNormalizedIntertwiningFamily` for `μ`, `ω` a quasicharacter of `kpPowerCenterPreimage D c`
extending `ε` with real exponent `λ`, `α = (i, j)` with `i < j`, `χ` a Hecke character which is
the root character of `α`, `s = Equiv.swap i j`, `w` a permutation, `f ∈ 𝓕₀(ω)` and `F` the flat
family through `f`. Then at every `ν` in the strip `n⟨λ + Re ν, β⟩ > -1` (every positive root
`β`) with `χ ‖·‖^{n(νᵢ - νⱼ)} = 1`, `N (w s) (F ν) = N w (F ν)`. -/
def KPNormalizedIntertwiningDivisorProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
    IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ i j : Fin r, i < j →
  ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (w : Equiv.Perm (Fin r)), ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
  ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
    IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
  ∀ ν : Fin r → ℂ,
    (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
    (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) →
    N (w * Equiv.swap i j) (F ν) = N w (F ν)

end Properties

/-- Existence of the normalized intertwining operators of Kazhdan and Patterson, for the number
field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedIntertwiningExistenceProperties`. -/
def KPNormalizedIntertwiningExistenceStatement : Prop :=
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
    KPNormalizedIntertwiningExistenceProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- The normalized intertwining operators of Kazhdan and Patterson on the divisors of the positive
roots, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and
Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPNormalizedIntertwiningDivisorProperties`. -/
def KPNormalizedIntertwiningDivisorStatement : Prop :=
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
    KPNormalizedIntertwiningDivisorProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
