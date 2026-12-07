import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement

/-!
# Whittaker coefficients of the exceptional forms: the criteria of Kazhdan and Patterson

Theorem II.2.5 of Kazhdan and Patterson (§II.2, p. 122) relates the Whittaker coefficients of the
residues `θ(·, f₀)` of the Eisenstein series at an exceptional quasicharacter `ω` to the local
Whittaker functionals on the components `V₀(ω_v)` of the exceptional representation:

* (a) if `V₀(ω_v)` has a nonzero Whittaker functional at every place `v` with `|n|_v = 1`, then the
  Whittaker coefficient of the residues is not identically zero (the function `c` of Theorem II.2.2
  is not zero);
* (b) if the space of Whittaker functionals on `V₀(ω_v)` has dimension `1` at every place `v`
  with `|n|_v = 1`, then it has dimension `1` at every place.

This module states the theorem for the number field cover of `GL_{r+1}(𝔸_K)` built from the Hilbert
symbol of Kazhdan and Patterson, with the conclusion of (b) at the finite places. It defines

* `KPFinitePlaceWhittakerRankSatisfies`: at a finite place `v`, the dimension of the space of
  Whittaker functionals on every realization of `V₀(ω_v)` as the image of the standard intertwining
  integral on a principal series of the local cover satisfies a given condition;
* `KPThetaWhittakerCriteriaProperties` and `KPThetaWhittakerCriteriaStatement`, the assertion.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- At the finite place `v`, the dimension of the space of Whittaker functionals on every
realization of the local component `V₀(ω_v)` of the exceptional representation satisfies `p`. The
realizations are those of `KPThetaFiniteComponentProperties`: local splitting data `D_v` for the
cocycle `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` of the local theory whose topology makes
the isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the factor at `v` of the adelic
cover a homeomorphism, inducing data `P` for `σ_v` with the faithful character `ε ∘ ι_v⁻¹` of
`μ_n(K_v)` and central character `ω` through the inclusion `j_v`
(`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`) on the central elements that `j_v` sends to
`kpPowerCenterPreimage`, a lift `g` of the longest permutation, a Haar measure `μ` and an
intertwiner `I` given by the standard integral. For each nontrivial additive character `ψ` of
`K_v`, the space `kpWhittakerFunctionals` of `ψ`-Whittaker functionals on the image of `I` has a
dimension satisfying `p`. -/
def KPFinitePlaceWhittakerRankSatisfies (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) (p : Cardinal.{u} → Prop) : Prop :=
  ∀ Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)),
    @IsHomeomorph _ _ _ Dv.topology
      (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) →
  ∀ P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε),
    (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1))
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
      (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
          kpPowerCenterPreimage D₀ c),
      P.centralCharacter z = ω ⟨_, hz⟩) →
  ∀ (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
      GeneralLinear.permutation (r + 1) (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm),
    letI := Dv.topology
    let U' := kpIntertwiningSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlace_natCast_ne_zero v) g
    letI : MeasurableSpace U' := kpIntertwiningBorel
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlace_natCast_ne_zero v) g
    ∀ μ : Measure U', μ.IsHaarMeasure →
    ∀ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
      HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I →
    ∀ ψ : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion,
      p (Module.rank ℂ (kpWhittakerFunctionals
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
        (kpFinitePlace_natCast_ne_zero v) ψ
        (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation))

variable [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- Theorem II.2.5 of Kazhdan and Patterson on the number field cover of `GL_{r+1}(𝔸_K)` built with
their Hilbert symbol from the supplied Steinberg data, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and the lift `σ` of the
rational points. Let `ω` be an exceptional quasicharacter of `kpPowerCenterPreimage D c` extending
`ε`, with real exponent `λ`, root characters `χ i j` and their completed L-functions `Λ i j`, let
`Eis` and `U` satisfy the defining properties of the continued Eisenstein series as in
`KPExceptionalResidueProperties`, and let `θ` be a residue of `Eis` at `0` on `𝓕₀(ω)`.

* (a) If at every finite place `v` with `|n|_v = 1` the Whittaker functionals on `V₀(ω_v)` form a
  nonzero space (`KPFinitePlaceWhittakerRankSatisfies` with `0 < ·`), then for every nontrivial
  continuous character `ψ` of `𝔸_K` trivial on `K` some `f₀ ∈ 𝓕₀(ω)` has a Whittaker coefficient
  `borelWhittakerCoefficient` of `θ f₀`, for the lifts of the unipotent radicals
  `kpNumberFieldUnipotentLiftFamily`, that is not identically zero.
* (b) If at every finite place `v` with `|n|_v = 1` these spaces have dimension `1`, then they have
  dimension `1` at every finite place. -/
def KPThetaWhittakerCriteriaProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K,
      (∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ,
      (∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin (r + 1) → ℂ)),
      (∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·)) →
      ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
        (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
        ∃ f₀ ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) ψ
              (θ f₀)) ≠ 0) ∧
    ((∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
      ∀ v : HeightOneSpectrum (𝓞 K),
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1))

end Properties

/-- **Kazhdan–Patterson, Theorem II.2.5**, with the conclusion of part (b) at the finite places.
For the number field cover of `GL_{r+1}(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPThetaWhittakerCriteriaProperties`: (a) if the
exceptional local components `V₀(ω_v)` have Whittaker functionals at the finite places with
`|n|_v = 1`, the residues `θ` have a Whittaker coefficient that is not identically zero; (b) if
the spaces of Whittaker functionals on the `V₀(ω_v)` have dimension `1` at those places, they have
dimension `1` at every finite place. -/
def KPThetaWhittakerCriteriaStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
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
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaWhittakerCriteriaProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end Langlands.KazhdanPatterson
