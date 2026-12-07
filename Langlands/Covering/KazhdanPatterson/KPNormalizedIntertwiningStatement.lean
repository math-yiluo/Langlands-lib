import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# The L-normalized continued intertwining integrals of Kazhdan and Patterson

This module states two properties of the meromorphically continued intertwining integrals
`M(w, ν) f` of the Borel Eisenstein series on the cover of `GL_r(𝔸_K)` of Kazhdan and Patterson
(*Metaplectic forms*, §II.1, pp. 110–113). Write `χ_α` for the root characters `ω_α^n` of the
positive roots `α = (i, j)`, `i < j`, `Λ_α` for their completed L-functions and
`z_α(ν) = n(νᵢ - νⱼ)`.

* `KPNormalizedIntertwiningHolomorphyProperties`: near every point of the closed positive chamber,
  `M(w, ν) f` is `∏_{α > 0, wα < 0} Λ_α(z_α) / Λ_α(1 + z_α)` times a function holomorphic in `ν`,
  uniformly in the group variable. This is the normalization of Kazhdan and Patterson (p. 110,
  last display) of `I_w` by `∏ L(ω_α^n) / L(‖·‖ ω_α^n)` and L-normalized local operators, together
  with the holomorphy of the normalized operators near the closed positive chamber.
* `KPIntertwiningDivisorPairingProperties`: on the divisor `ω_α^n = 1` of a positive root
  `α = (i, j)`, the functions `g ↦ ‖t‖^{wν} M(w, ν) f (g)` and
  `g ↦ ‖t‖^{w s_α ν} M(w s_α, ν) f (g)` are opposite, `s_α` the transposition of `i` and `j`. This
  is the cancellation of residues on pp. 112–113.

`KPNormalizedIntertwiningHolomorphyStatement` and `KPIntertwiningDivisorPairingStatement` assert
them for the Kazhdan–Patterson cover built from their Hilbert symbol. The statements are not proved
here. See the paired Markdown.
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

/-- Holomorphy of the L-normalized continued intertwining integrals near the closed positive
chamber, for the cover given by `D` with the lift `σ` of the rational points. Let `μ` be an additive
Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1`, `ω` a quasicharacter of `kpPowerCenterPreimage D c`
extending `ε` with real exponent `λ`, `χ i j` (`i < j`) Hecke characters which are its root
characters, `Λ i j` their completed L-functions, `w` a permutation and `f ∈ 𝓕₀(ω)`. Let `M` be a
continuation of `M(w, ν) f`: `ν ↦ M ν g` is meromorphic with domain of holomorphy `DM` for every
`g`, and where `λ + Re ν - ρ` lies in the open dominant chamber,
`I_w (F ν) g = ‖t‖^{wν} M ν g` for the flat family `F` through `f` and the diagonal `t` of an
Iwasawa factorization of the image of `g`. Then for every `ν₀` with `λ + Re ν₀` in the closed
dominant chamber there is a neighbourhood `W` of `ν₀` such that for every `g` there is a function
`h` holomorphic on `W` with
`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) M ν g = (∏_{α ∈ N(w)} Λ_α(z_α(ν))) h ν`
at every `ν ∈ W ∩ DM` at which these values of the `Λ_α` are analytic. Here
`N(w) = {(i, j) : i < j, w j < w i}` is the set of positive roots `α` with `wα < 0` and
`z_α(ν) = n(νᵢ - νⱼ)`. -/
def KPNormalizedIntertwiningHolomorphyProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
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
              borelHeightCharacter (fun i => ν (w⁻¹ i)) t * M ν g) →
    ∀ ν₀ : Fin r → ℂ, (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
      ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
        DifferentiableOn ℂ h W ∧
        ∀ ν ∈ W ∩ DM,
          (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
            AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) ∧
              AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2))) →
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * M ν g =
            (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
              Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * h ν

/-- Pairing of the continued intertwining integrals on the divisor `ω_α^n = 1`, for the cover
given by `D` with the lift `σ` of the rational points. Let `μ` be an additive Haar measure on `𝔸_K`
with `meas(𝔸_K / K) = 1`, `ω` a quasicharacter of `kpPowerCenterPreimage D c` extending `ε` with
real exponent `λ`, `α = (i, j)` with `i < j`, `χ` a Hecke character which is the root character
of `α`, `w` a permutation, `s = Equiv.swap i j` and `f ∈ 𝓕₀(ω)`. Let `M₁` and `M₂` be
continuations of `M(w, ν) f` and `M(w s, ν) f` (meromorphic with domains of holomorphy `D₁`, `D₂`
for every `g`, and equal to the intertwining integrals divided by the height characters where
`λ + Re ν - ρ` lies in the open dominant chamber). Let `ν₁` satisfy `χ ‖·‖^{n(ν₁ i - ν₁ j)} = 1`
and `n⟨λ + Re ν₁, β⟩ > -1` for every positive root `β`. If, at a point `g` with Iwasawa diagonal
`t`, the functions `ν ↦ M₁ ν g` and `ν ↦ M₂ ν g` agree near `ν₁` with functions `c₁`, `c₂`
analytic at `ν₁`, then `‖t‖^{wν₁} c₁(ν₁) + ‖t‖^{w s ν₁} c₂(ν₁) = 0`. -/
def KPIntertwiningDivisorPairingProperties : Prop :=
  ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ i j : Fin r, i < j → ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ →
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
    ∀ ν₁ : Fin r → ℂ,
      (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₁ i - ν₁ j)) = 1) →
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν₁ m).re) - (l k + (ν₁ k).re)) < 1) →
    ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
    ∀ c₁ c₂ : (Fin r → ℂ) → ℂ, AnalyticAt ℂ c₁ ν₁ → AnalyticAt ℂ c₂ ν₁ →
      (∀ᶠ ν in 𝓝 ν₁, ν ∈ D₁ → M₁ ν g = c₁ ν) → (∀ᶠ ν in 𝓝 ν₁, ν ∈ D₂ → M₂ ν g = c₂ ν) →
      borelHeightCharacter (fun k => ν₁ (w⁻¹ k)) t * c₁ ν₁ +
          borelHeightCharacter (fun k => ν₁ ((w * Equiv.swap i j)⁻¹ k)) t * c₂ ν₁ = 0

end Properties

/-- Holomorphy of the L-normalized continued intertwining integrals of Kazhdan and Patterson near
the closed positive chamber, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert
symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with
parameter `c`, its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and
every injective character `ε : μ_n(K) →* ℂˣ`: the cover satisfies
`KPNormalizedIntertwiningHolomorphyProperties`. -/
def KPNormalizedIntertwiningHolomorphyStatement : Prop :=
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
    KPNormalizedIntertwiningHolomorphyProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

/-- Pairing of the continued intertwining integrals of Kazhdan and Patterson on the divisors
`ω_α^n = 1`, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan
and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective
character `ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPIntertwiningDivisorPairingProperties`. -/
def KPIntertwiningDivisorPairingStatement : Prop :=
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
    KPIntertwiningDivisorPairingProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
