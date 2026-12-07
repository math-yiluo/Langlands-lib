import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# The finite expansion of the Whittaker coefficients of the Eisenstein series

This module states, for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson (*Metaplectic forms*, §II.2, pp. 119–120), the finite expansion of the
Whittaker coefficient of the Eisenstein series in its range of absolute convergence: for every
large finite set `S` of places and every `ν` with `λ + Re ν - ρ` in the open dominant chamber,
`W(E(f₀_ν)) = ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_ν(η) Λ_S(η, f_ν)` for all pure tensors `f`
spherical outside `S` with `f₀(g) = ∑_t f(σ(t) g)`, with coefficients `c_ν(η)` that do not depend
on `f`. Here `f₀_ν` and `f_ν` are the flat families through `f₀` and `f`, `W` is
`borelWhittakerCoefficient` at `1` and `Λ_S = kpPlaceSetWhittakerIntegral` over `G̃_𝔸(S)`.

It defines

* `KPPlaceSetTorusCosets D H S`, the right cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)`, the index set of the
  sums of `IsKPThetaWhittakerCoefficientAt`;
* `KPEisensteinWhittakerPlaceSetExpansionProperties` and
  `KPEisensteinWhittakerPlaceSetExpansionStatement`, the expansion on a restricted product cover
  and on the cover of `KPThetaWhittakerStatement`.

The statement is not proved here.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- The right cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` of Kazhdan and Patterson (p. 119), with
`H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S` and
`H̃_{*,𝔸}(S) = kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S`: the index set of the sums of
`IsKPThetaWhittakerCoefficientAt`. -/
abbrev KPPlaceSetTorusCosets (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (S : Finset (KTheory.NumberFieldPlace K)) : Type _ :=
  Quotient (QuotientGroup.rightRel
    ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
      (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)))

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The finite expansion of the Whittaker coefficient of the Eisenstein series in its range of
absolute convergence (Kazhdan and Patterson, pp. 119–120). Let `ω` be a quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter` with real exponent `λ`, `H` a family of local
maximal commutative subgroups as in `IsKPLocalMaximalAbelianFamily`, `ω'` a quasicharacter of
`H̃_{*,𝔸}` as in `IsKPStarCharacter`, and `ψ` a nontrivial continuous character of `𝔸_K` trivial on
`K`. There is a finite set `S₀` of places such that for every finite `S ⊇ S₀` the cosets
`H̃_{*,𝔸}(S) \ H̃_𝔸(S)` are finite, and for every `ν` with `λ + Re ν - ρ` in the open dominant chamber
there are coefficients `c_ν(η)` such that for all `f₀ ∈ 𝓕₀(ω)` and all `f ∈ 𝓕_*(ω')` with
`f₀(g) = ∑_t f(σ(t) g)` that are pure tensors spherical outside `S` (the two conditions of
`IsKPThetaWhittakerCoefficientAt`), the Whittaker coefficient of the Eisenstein series of `f₀_ν` is `∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_ν(η) Λ_S(η, f_ν)`, where
`f₀_ν` and `f_ν` are the flat families through `f₀` and `f`, `η` runs through representatives of
the cosets and `Λ_S = kpPlaceSetWhittakerIntegral` over `G̃_𝔸(S)`. -/
def KPEisensteinWhittakerPlaceSetExpansionProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S →
      Finite (KPPlaceSetTorusCosets D H S) ∧
      ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∃ cν : KPPlaceSetTorusCosets D H S → ℂ,
      ∀ f₀ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        (∀ g : D.cocycle.Extension,
          f₀ g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
            f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) →
        (∃ F : ∀ v, (D.localCocycle v).Extension → ℂ,
          (∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1) ∧
          ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v)) →
        (∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)),
          ∀ g : D.cocycle.Extension, f (g * y) = f g) →
        (letI := D.adelicTopology;
          borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
            (kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f₀ ν)) 1) =
          ∑ᶠ q : KPPlaceSetTorusCosets D H S, cν q *
            (letI := D.adelicTopology;
             kpPlaceSetWhittakerIntegral
              (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
              (kpPlaceSetCover D S : Set D.cocycle.Extension)
              (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (Quotient.out q).1)

end Properties

/-- The finite expansion of the Whittaker coefficient of the Eisenstein series in its range of absolute
convergence, `KPEisensteinWhittakerPlaceSetExpansionProperties`, on the number field cover of
`KPThetaWhittakerStatement`, with the same data and hypotheses. -/
def KPEisensteinWhittakerPlaceSetExpansionStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPEisensteinWhittakerPlaceSetExpansionProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
