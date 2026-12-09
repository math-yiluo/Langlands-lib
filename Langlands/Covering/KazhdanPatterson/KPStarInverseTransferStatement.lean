import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction

/-!
# The inverse of the realization of `𝓕₀(ω)` through a maximal abelian subgroup

Kazhdan and Patterson (p. 109) identify the space `𝓕₀(ω)` of sections of their Eisenstein series
with the space `𝓕_*(ω_*)` of functions induced from a quasicharacter `ω_*` of the restricted
product `H̃_{*,𝔸}` of local maximal abelian subgroups of the torus cover. As printed, the map
`𝓕₀(ω) → 𝓕_*(ω_*)` is `f_*(g) = ∫_{H̃_{n,𝔸} Z̃_𝔸 \ H̃_{*,𝔸}} (ω_* μ_𝔸)(h)⁻¹ f(h g) dh` and its
inverse is `f(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(h g)`.

The integrand is invariant under the rational elements `H_{*,k}` of `H̃_{*,𝔸}`, and the summand is
constant on the cosets of `H_{*,k}`, which contains `H*_{n,k} Z*_k` with a finite index `N`.
Regrouped, the printed average is `m Φ`. Here `Φ` is the average over
`H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)` against an invariant probability measure
(`kpSectionAverage`), and `m` is the total mass of the image of the printed measure there. The
printed sum is `N T`, where `T f_*(g) = ∑_{h ∈ H_{*,k} \ H_k} f_*(h g)` is the sum over the rational
torus modulo `H_{*,k}`. Mutual inversion of the printed maps fixes only the product, `N m = 1`; it
would permit reciprocal rescalings of the two individual maps. This module uses the probability
average `Φ` and the regrouped sum `T`, which are then mutually inverse; the second inversion
formula checks this normalization directly.

This module defines the regrouped sum (`kpStarTransfer`) and states the two inversion formulas in
this normalization (`KPStarInverseTransferStatement`) for the number field cover built from the
Hilbert symbol of Kazhdan and Patterson. The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Transfer

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)

/-- The subgroup `H_{*,k}` of Kazhdan and Patterson (p. 109): the rational diagonal matrices whose
image under `σ` lies in the restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H` of the local
subgroups `H v`. -/
def kpRationalStarTorus (H : ∀ v, Subgroup (D.localCocycle v).Extension) :
    Subgroup (Fin r → Kˣ) :=
  (kpAdelicLocalProduct D H).comap (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K))

/-- The sum `g ↦ ∑_{h ∈ H_{*,k} \ H_k} W(h g)` over the rational diagonal torus `H_k` modulo
`H_{*,k} = kpRationalStarTorus D σ H`, the rational torus acting through `σ`; each class `q` is
represented by `Quotient.out q`. This is the inverse map of Kazhdan and Patterson (p. 109), printed
as a sum over `H*_{n,k} Z*_k \ H*_k`, regrouped modulo `H_{*,k}`. For a function `W` with
`W(h x) = ω_*(h) δ_B^{1/2}(h) W(x)` on `H̃_{*,𝔸}`, where `ω_*` is trivial on the images of the
rational diagonal matrices, the summands do not depend on the representatives. -/
def kpStarTransfer (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (W : D.cocycle.Extension → ℂ) (g : D.cocycle.Extension) : ℂ :=
  ∑' q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H,
    W (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g)

end Transfer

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

/-- The inversion formulas of Kazhdan and Patterson (p. 109) on the cover given by `D` with the
lift `σ` of the rational points. Let `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` as in
`IsKPEisensteinCharacter`, `H` a family of local maximal abelian subgroups as in
`IsKPLocalMaximalAbelianFamily` whose restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H`
contains `H̃_{n,𝔸} Z̃_𝔸` and lies in `H̃_𝔸`, `ω'` a quasicharacter of `H̃_{*,𝔸}` as in
`IsKPStarCharacter`, and `μ` a probability measure on the quotient `kpStarQuotient D c σ H` (with
its quotient topology and Borel sets) invariant under `H̃_{*,𝔸}`. Write `Φ = kpSectionAverage`
for the average `g ↦ ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ` and
`T W (g) = ∑_{h ∈ H_{*,k} \ H_k} W(h g)` (`kpStarTransfer`). Then:

* for every `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and every `g`, the family
  `q ↦ Φ f (σ(q) g)` over the classes `q ∈ H_k / H_{*,k}` (each represented by `Quotient.out q`)
  is summable with sum `f(g)`; that is, `f = T (Φ f)`;
* for every function `W` on the cover with `W(h x) = ω'(h) δ_B^{1/2}(h) W(x)` for all
  `h ∈ H̃_{*,𝔸}` and all `x`, such that for every `x` only finitely many classes `q` have
  `W(σ(q) x) ≠ 0`, the average of `T W` is `W`: `Φ (T W) = W`. -/
def KPStarInverseTransferProperties : Prop :=
  letI := D.adelicTopology
  ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
  ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
  ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (ω' : kpAdelicLocalProduct D H →* ℂˣ),
    IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
  letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
  ∀ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ →
    SMulInvariantMeasure (kpAdelicLocalProduct D H) (kpStarQuotient D c σ H) μ →
  (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
    HasSum (fun q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H =>
      kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
        (kpRationalPowerCenterSubgroup D c σ)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f
        (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g)) (f g)) ∧
  ∀ W : D.cocycle.Extension → ℂ,
    (∀ (h : kpAdelicLocalProduct D H) (x : D.cocycle.Extension),
      W ((h : D.cocycle.Extension) * x) =
        (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D)
          ⟨h, hT.trans (kpAdelicTorusPreimage_le_borelPreimage D) h.2⟩ : ℂ) * W x) →
    (∀ x : D.cocycle.Extension,
      (Function.support fun q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H =>
        W (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x)).Finite) →
    ∀ x : D.cocycle.Extension,
      kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
          (kpRationalPowerCenterSubgroup D c σ)
          (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ
          (kpStarTransfer D σ H W) x = W x

end Properties

/-- The inversion formulas of Kazhdan and Patterson (p. 109) for the realization of `𝓕₀(ω)`
through `H̃_{*,𝔸}`, for the number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ` and all topologies on the local covers making them topological groups, with the
lifted levels open at almost all places and the projections to `GL_r(K_v)` local homeomorphisms,
the cover satisfies `KPStarInverseTransferProperties`. -/
def KPStarInverseTransferStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ),
    Function.Injective ε →
    KPStarInverseTransferProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
