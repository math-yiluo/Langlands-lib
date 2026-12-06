import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms

/-!
# The residues of the Kazhdan–Patterson Eisenstein series at the exceptional points

This module states the existence and the first properties of the residues
`θ(g, f₀) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n)^{-1}) E(g, ω', f₀)` of Kazhdan and Patterson
(§II.1, p. 113) at an exceptional quasicharacter `ω`, one with `ω_α^n = ‖·‖` for every simple
root `α`, for the number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol, with its
rational splitting: the limit exists for every section of the flat family, it is a smooth
metaplectic form, and `f₀ ↦ θ(·, f₀)` commutes with right translations. The span of the residues is
then the space `V_θ` of the global exceptional representation of §II.2 (p. 118).

`IsKPAdelicExceptionalCharacter` expresses that `ω` is exceptional through the section-free root
characters of `IsKPRootPowerHeckeCharacter`. `IsKPExceptionalResidue` says that a function `θ` is
the limit at the parameter `0` of the continued Eisenstein series normalized by the completed
L-functions. `KPExceptionalResidueProperties` formulates the assertions for a cover given by
restricted-product cocycle data with coefficients killed by `n`, for every function satisfying the
defining properties of the continued Eisenstein series; `KPExceptionalResidueStatement` asserts
them for the Kazhdan–Patterson cover built from their Hilbert symbol. The statement is not proved
here.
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

/-- `ω` is exceptional in the sense of Kazhdan and Patterson (§II.1, p. 113): its root character
`ω_α^n` is the idele norm `‖·‖` for every simple root `α = (i, i + 1)`. The root characters are
expressed without a section of the cover, as in `IsKPRootPowerHeckeCharacter`: for every idele `x`
and all lifts `m` of the diagonal matrix with `x` in position `i` and `x⁻¹` in position `i + 1`,
and `m'` of the diagonal matrix with `-1` in position `i`,
`ω(m^n [m, m']^{n(n-1)/2}) = ‖x‖`. -/
def IsKPAdelicExceptionalCharacter (ω : kpPowerCenterPreimage D c →* ℂˣ) : Prop :=
  ∀ (i j : Fin r), j.val = i.val + 1 → ∀ (x : Ideles K) (m m' : D.cocycle.Extension),
    kpNumberFieldAdelicProjection D m =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
          (Pi.mulSingle i x * Pi.mulSingle j x⁻¹) →
    kpNumberFieldAdelicProjection D m' =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
          (Pi.mulSingle i (-1)) →
    ∀ hm : m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) ∈ kpPowerCenterPreimage D c,
      ((ω ⟨_, hm⟩ : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)

/-- `θ` is the residue of the continued Eisenstein series `Eis` at the parameter `0`, normalized
by the completed L-functions `Λ` of the root characters: for every section `f` in `S` and every
`g`, `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹ · Eis ν f g` tends to `θ f g` as `ν` tends to `0` through
the points of the domain `U` at which every `Λ i j` is analytic at `n(ν i - ν j)`. In the
residue properties below, `Λ i j` is the completed L-function of the root character `(i, j)` of
the quasicharacter `ω` of the sections, in Tate's normalization. For `α = (i, j)`, the completed
L-function `L((ω|·|^ν)_α^n)` of Kazhdan and Patterson is `π^{r₂}` times `Λ i j (n(ν i - ν j))`,
where `r₂` is the number of complex places of `K`, so their residue is `π^{-r₂ r(r-1)/2}` times
the limit `θ f g` formed with `Λ`. -/
def IsKPExceptionalResidue (S : Set (D.cocycle.Extension → ℂ)) (Λ : Fin r → Fin r → ℂ → ℂ)
    (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
    (U : Set (Fin r → ℂ)) (θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ) : Prop :=
  ∀ f ∈ S, ∀ g : D.cocycle.Extension,
    Tendsto
      (fun ν : Fin r → ℂ =>
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Eis ν f g)
      (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
      (𝓝 (θ f g))

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The residues of the Eisenstein series at the exceptional points, on the cover given by `D`,
with the lift `σ` of the rational points. For every exceptional quasicharacter `ω` of
`kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, let `χ i j` (`i < j`) be its root
characters, `Λ i j` their completed L-functions, and let `Eis ν f` and the open set `U` satisfy the
defining properties of the continued Eisenstein series: where `λ + Re ν - ρ` lies in the open
dominant Weyl chamber, `Eis ν f` is the Eisenstein series `kpEisensteinSeries D σ (F ν)` of the flat
family `F` through `f ∈ 𝓕₀(ω)`, and for every `f ∈ 𝓕₀(ω)` and every `g` the function
`ν ↦ Eis ν f g` is meromorphic with domain of holomorphy `U`. Then

* there is a residue `θ` of `Eis` at `0` on `𝓕₀(ω)` (`IsKPExceptionalResidue`);
* for every such `θ` and every `f ∈ 𝓕₀(ω)`, `θ f` is a smooth metaplectic form, and
  `θ (R(h) f) = R(h) (θ f)` for every `h` in the cover, `R` denoting right translation. -/
def KPExceptionalResidueProperties : Prop :=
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
      (∃ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ) ∧
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          IsKPSmoothMetaplecticForm D σ ε (θ f) ∧
          ∀ h : D.cocycle.Extension,
            θ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
              Whittaker.rightTranslation ℂ D.cocycle.Extension h (θ f)

end Properties

/-- The residues of the Eisenstein series of Kazhdan and Patterson at the exceptional points
(§II.1, p. 113, and §II.2, p. 118), for the number field cover of `GL_r(𝔸_K)` built from the
Hilbert symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with
parameter `c`, and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for
every injective character `ε : μ_n(K) →* ℂˣ` (the embedding of the coefficients fixed by Kazhdan and
Patterson, §II.1), the cover satisfies `KPExceptionalResidueProperties`. -/
def KPExceptionalResidueStatement : Prop :=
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
    KPExceptionalResidueProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
