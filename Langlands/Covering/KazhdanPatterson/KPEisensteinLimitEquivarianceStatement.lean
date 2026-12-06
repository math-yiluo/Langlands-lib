import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters

/-!
# Equivariance of the normalized limits of the continued Eisenstein series

Let `Eis ν f` be the continued Eisenstein series of the Kazhdan–Patterson cover, characterized as
in `KPExceptionalResidueProperties` (the Eisenstein series of the flat family through `f` where
`λ + Re ν - ρ` lies in the open dominant chamber, i.e. adjacent gaps of `λ + Re ν` exceed `1`, and
meromorphic in `ν`, holomorphic on one open dense set `U` for all `f` and `g`). Fix `ν₀` with
`λ + Re ν₀` strictly decreasing (the open positive chamber) and a function `a` holomorphic at `ν₀`
such that, for every section `f` and every `g`, `a ν · Eis ν f g`
agrees on `U` near `ν₀` with a function holomorphic at `ν₀`, whose value at `ν₀` is `N f g`. Then
`N` is equivariant for the induced representation at `ν₀`: if the flat family through `f'` at `ν₀`
is the right translate by `h` of the flat family through `f` at `ν₀`, then `N f'` is the right
translate by `h` of `N f`.

`KPEisensteinLimitEquivarianceStatement` asserts this for the cover of Kazhdan and Patterson. It is
not proved here. The theorem `IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance`
derives from it the equivariance of the residues at the exceptional points, given the holomorphy at
`0` of the normalized series.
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

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Equivariance of the normalized limits of the continued Eisenstein series, on the cover given
by `D`, with the lift `σ` of the rational points. For every quasicharacter `ω` of
`kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, let `Eis ν f` and the open set
`U` satisfy the defining properties of the continued Eisenstein series, as in
`KPExceptionalResidueProperties`. Let `ν₀ ∈ ℂʳ` be such that `λ + Re ν₀` is strictly decreasing
(the open positive chamber), let `a` be holomorphic at `ν₀`, and let `N` be
such that for every `f ∈ 𝓕₀(ω)` and every `g` there is a function `H` holomorphic at `ν₀` with
`H ν₀ = N f g` and `a ν · Eis ν f g = H ν` for all `ν ∈ U` near `ν₀`. Then for all `f, f' ∈ 𝓕₀(ω)`
and every `h` in the cover: if the flat families `F`, `F'` through `f`, `f'` satisfy
`F' ν₀ = R(h) (F ν₀)`, then `N f' = R(h) (N f)`, `R` denoting right translation. -/
def KPEisensteinLimitEquivarianceProperties : Prop :=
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
      ∀ ν₀ : Fin r → ℂ, (∀ i j : Fin r, i < j → l j + (ν₀ j).re < l i + (ν₀ i).re) →
      ∀ a : (Fin r → ℂ) → ℂ, AnalyticAt ℂ a ν₀ →
      ∀ N : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
          ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H ν₀ ∧ H ν₀ = N f g ∧
            ∀ᶠ ν in 𝓝 ν₀, ν ∈ U → a ν * Eis ν f g = H ν) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ (h : D.cocycle.Extension) (F F' : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f' F' →
          F' ν₀ = Whittaker.rightTranslation ℂ D.cocycle.Extension h (F ν₀) →
          N f' = Whittaker.rightTranslation ℂ D.cocycle.Extension h (N f)

variable {D c hOpen hπ hA σ hσ ε}

/-- The residues at an exceptional point are equivariant, given the equivariance of normalized
limits and the holomorphy of the normalized series at `0`. For an exceptional `ω`, `λ` is strictly
decreasing, so `0` lies in the open positive chamber. Let `C` be holomorphic at `0` and agree
near `0` with the reciprocal of the normalizing product of `IsKPExceptionalResidue` wherever every
factor is analytic (for an exceptional `ω`, such a `C` is given by
`IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`). Suppose every `Λ i j` is
meromorphic on `ℂ` and, for every section `f` and every `g`, `C ν · Eis ν f g` agrees on `U` near
`0` with a function holomorphic at `0`. Then every residue `θ` satisfies
`θ (R(h) f) = R(h) (θ f)` whenever `f` and `R(h) f` are sections. -/
theorem IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance
    (hE : KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {C : (Fin r → ℂ) → ℂ} (hCa : AnalyticAt ℂ C 0)
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    (hH : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν)
    {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {h : D.cocycle.Extension}
    (hfh : Whittaker.rightTranslation ℂ D.cocycle.Extension h f ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    θ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
      Whittaker.rightTranslation ℂ D.cocycle.Extension h (θ f) := by
  have hUd : Dense U := (hmer 0 (Submodule.zero_mem _) 1).2.1
  have hN : ∀ f₁ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = θ f₁ g ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f₁ g = H ν := by
    intro f₁ hf₁ g
    obtain ⟨H, hHa, hHeq⟩ := hH f₁ hf₁ g
    exact ⟨H, hHa, (hθ.eq_of_eventually_eq hΛ hUd hC hf₁ hHa.continuousAt hHeq).symm, hHeq⟩
  have hpos : ∀ i j : Fin r, i < j →
      l j + ((0 : Fin r → ℂ) j).re < l i + ((0 : Fin r → ℂ) i).re := by
    intro i j hij
    have hgap := hexc.natCast_mul_sub_eq hl hij.le
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hji : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
    simp only [Pi.zero_apply, Complex.zero_re, add_zero]
    nlinarith
  set p := kpNumberFieldAdelicProjection D
  refine hE ω l hω hl Eis U hEis hmer 0 hpos C hCa θ hN f hf _ hfh h (flatBorelFamily p f)
    (flatBorelFamily p (Whittaker.rightTranslation ℂ D.cocycle.Extension h f))
    (isFlatBorelFamily_flatBorelFamily p f)
    (isFlatBorelFamily_flatBorelFamily p _) ?_
  simp only [flatBorelFamily_zero]

end Properties

/-- Equivariance of the normalized limits of the continued Eisenstein series of Kazhdan and
Patterson, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and
Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPEisensteinLimitEquivarianceProperties`. -/
def KPEisensteinLimitEquivarianceStatement : Prop :=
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
    KPEisensteinLimitEquivarianceProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
