import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceStatement
import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries

/-! # The Jacquet integrals on the genuine principal series

Kazhdan and Patterson (Metaplectic forms, §I.3, pp. 74–75) attach to every element `η` of the
covered torus `H̃` the Jacquet integral `⟨λ_η, f⟩ = ∫_{N₊} ē(n) f(η w₀⁻¹ n) dn` on the genuine
principal series `V(ω')`, where `e` is the standard generic character of the upper unipotent
group `N₊` and `w₀` is the longest Weyl element. For dominant `ω` the integral converges
absolutely, `λ_η` is a Whittaker functional, `λ_{hη} = (ω'δ^{1/2})(h) λ_η` for `h ∈ H̃_*`
(Lemma I.3.1 supplies `f_η` with `λ_{η'}(f_η) ≠ 0` exactly when `η'⁻¹ η ∈ H̃_*`), and the `λ_η`
span the space of Whittaker functionals (p. 75, from Lemma I.3.2).

`kpWhittakerIntegrand` is the integrand on the lifted upper unipotent group,
`HasKPWhittakerIntegral` says that a linear form is the absolutely convergent integral, and
`KPWhittakerIntegralStatement` asserts the facts above for the covers of `GL_{r+1}` of Kazhdan
and Patterson.
-/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The Borel measurable structure of the lifted upper unipotent group. -/
abbrev kpWhittakerBorel : MeasurableSpace (kpWhittakerSubgroup σ D hn) :=
  letI := D.topology
  borel _

variable {σ D} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The integrand `u ↦ conj (θ_ψ u) · f (η g⁻¹ u)` of the Jacquet integral, on the lifted upper
unipotent group, where `f` is read through its scalar value. -/
def kpWhittakerIntegrand (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (η g : σ.Extension) (f : letI := D.topology; (P.principalSeries hn).obj) :
    kpWhittakerSubgroup σ D hn → ℂ :=
  fun u => starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
    P.scalarValue hn f (η * g⁻¹ * u.val)

/-- `ℓ` is the Jacquet integral at `η` for the element `g` and the measure `μ`: the integrand is
integrable for every `f` and `ℓ f` is its integral. -/
def HasKPWhittakerIntegral (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (η g : σ.Extension) (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (ℓ : letI := D.topology; Module.Dual ℂ (P.principalSeries hn).obj) : Prop :=
  letI := D.topology
  letI : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  ∀ f : (P.principalSeries hn).obj,
    Integrable (kpWhittakerIntegrand hn P ψ η g f) μ ∧
      ℓ f = ∫ u, kpWhittakerIntegrand hn P ψ η g f u ∂μ

/-- The factor `(ω' δ^{1/2})(h)` for `h` in the maximal commutative subgroup of `P`: the inducing
character times the half modulus of the lifted upper triangular parabolic. Left translation by
`h` multiplies scalar values of the genuine normalized principal series by this factor. -/
def kpWhittakerShiftFactor (P : KPPrincipalSeriesCharacter σ D ε) (h : P.subgroup) : ℂ :=
  letI := D.topology
  letI : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  (P.character h : ℂ) *
    ((kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))).halfModulus
      ⟨h.val.val, h.val.property⟩ : ℂ)

end Integral

/-- At a fixed cover of `GL_{r+1}` whose cocycle on the torus is the Kazhdan–Patterson pairing
with parameter `c`: for every inducing datum `P` in the convergence chamber of the longest
element (the root characters have norm less than one on a uniformizer), every lift `g` of the
longest permutation, every Haar measure `μ` on the lifted upper unipotent group and every
nontrivial additive character `ψ`, there is a family `ℓ` of linear forms on the genuine principal
series, indexed by the covered torus, such that
1. `ℓ η` is the absolutely convergent Jacquet integral at `η`;
2. each `ℓ η` is a Whittaker functional;
3. `ℓ (h η) = (ω' δ^{1/2})(h) · ℓ η` for `h` in the maximal commutative subgroup;
4. (Lemma I.3.1) for each `η` some `f` satisfies `ℓ η' f ≠ 0` exactly when `η'⁻¹ η` lies in the
   maximal commutative subgroup;
5. the `ℓ η` span the space of Whittaker functionals. -/
def KPWhittakerIntegralAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ,
      σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPPrincipalSeriesCharacter σ D ε) (π : Fˣ),
    FML.ord F (π : F) = 1 →
    (∀ i j : Fin (r + 1), i < j →
      ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π : ℂ)‖ < 1) →
    ∀ (g : σ.Extension), projection σ g = GeneralLinear.permutation (r + 1) F Fin.revPerm →
    letI := D.topology
    letI : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
    ∀ (μ : Measure (kpWhittakerSubgroup σ D hn)), μ.IsHaarMeasure →
    ∀ ψ : UnitaryAdditiveCharacter F,
    ∃ ℓ : leviPreimage (BlockShape.singletons (r + 1)) σ →
        Module.Dual ℂ (P.principalSeries hn).obj,
      (∀ η, HasKPWhittakerIntegral hn P ψ η.val g μ (ℓ η)) ∧
      (∀ η, ℓ η ∈ kpWhittakerFunctionals σ D hn ψ (P.principalSeries hn).obj.representation) ∧
      (∀ (h : P.subgroup) η, ℓ (h.val * η) = kpWhittakerShiftFactor hn P h • ℓ η) ∧
      (∀ η, ∃ f : (P.principalSeries hn).obj, ∀ η', ℓ η' f ≠ 0 ↔ η'⁻¹ * η ∈ P.subgroup) ∧
      Submodule.span ℂ (Set.range ℓ) =
        kpWhittakerFunctionals σ D hn ψ (P.principalSeries hn).obj.representation

/-- Kazhdan–Patterson, §I.3, pp. 74–75 (the Jacquet integrals `λ_η`, Lemma I.3.1 and the
spanning assertion following Lemma I.3.2), for the parameter `c` cover of `GL_{r+1}` over a
nonarchimedean local field containing the `n`-th roots of unity, built from their Hilbert symbol
or its inverse. -/
def KPWhittakerIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (r + 1) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) F))
      (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPWhittakerIntegralAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
