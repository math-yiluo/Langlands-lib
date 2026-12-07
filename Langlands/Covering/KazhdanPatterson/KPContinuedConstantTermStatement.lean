import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# The Borel constant term of the continued Kazhdan–Patterson Eisenstein series

This module states that the constant term along the Borel subgroup of the meromorphically
continued Eisenstein series of Kazhdan and Patterson (*Metaplectic forms*, §II.1) is meromorphic
with the same domain of holomorphy as the series, and that it is the sum over the Weyl group of the
continued intertwining integrals: Proposition II.1.2 of Kazhdan and Patterson, which the Library
proves in the range of absolute convergence (`KPEisensteinConstantTermStatement`), continued to
the whole parameter space.

`KPContinuedConstantTermProperties` formulates this for a cover given by restricted-product cocycle
data with coefficients killed by `n`; `KPContinuedConstantTermStatement` asserts it for the
Kazhdan–Patterson cover built from their Hilbert symbol. The statement is not proved here. See the
paired Markdown.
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

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The Borel constant term of the continued Eisenstein series on the cover given by `D`, with the
lift `σ` of the rational points. For every quasicharacter `ω` of `kpPowerCenterPreimage D c`
extending `ε` with real exponent `λ`, let `Eis ν f` and the open set `U` satisfy the defining
properties of the continued Eisenstein series, as in `KPEisensteinHolomorphyProperties`, and let
`f ∈ 𝓕₀(ω)`. Then there are an additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`,
functions `Mw w` and an open set `DM` such that:

* for every permutation `w` and every `g`, `ν ↦ Mw w ν g` is meromorphic with domain of
  holomorphy `DM`;
* where `λ + Re ν - ρ` lies in the open dominant chamber, `I_w (F ν) g = ‖t‖^{wν} Mw w ν g` for the
  flat family `F` through `f`, the intertwining integral `I_w` for `μ` and the diagonal `t` of an
  Iwasawa factorization of the image of `g`, where `(wν)ᵢ = ν (w⁻¹ i)`;
* for every `g`, `ν ↦ borelConstantTerm (Eis ν f) g` is meromorphic with domain of holomorphy `U`;
* at every `ν ∈ U ∩ DM`,
  `borelConstantTerm (Eis ν f) g = ∑_w ‖t‖^{wν} Mw w ν g`, the flat family through `Mw w ν`
  at `wν`.

The constant term is taken along the Borel subgroup with the unipotent lifts of
`kpNumberFieldUnipotentLiftFamily`. -/
def KPContinuedConstantTermProperties : Prop :=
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
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        letI := D.adelicTopology
        ∃ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ ∧
        ∃ (Mw : Equiv.Perm (Fin r) → (Fin r → ℂ) → D.cocycle.Extension → ℂ)
          (DM : Set (Fin r → ℂ)),
          (∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension),
            IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw w ν g) DM) ∧
          (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
            ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
              IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
              ∀ (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) (t : Fin r → Ideles K),
                IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
                borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                    μ w (F ν) g =
                  borelHeightCharacter (fun i => ν (w⁻¹ i)) t * Mw w ν g) ∧
          (∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
            (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
              (Eis ν f) g) U) ∧
          ∀ ν ∈ U ∩ DM, ∀ g : D.cocycle.Extension,
            borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (Eis ν f) g =
              ∑ w : Equiv.Perm (Fin r),
                flatBorelFamily (kpNumberFieldAdelicProjection D) (Mw w ν) (fun i => ν (w⁻¹ i)) g

end Properties

/-- The Borel constant term of the continued Eisenstein series of Kazhdan and Patterson, for the
number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`: the cover satisfies `KPContinuedConstantTermProperties`. -/
def KPContinuedConstantTermStatement : Prop :=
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
    KPContinuedConstantTermProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
