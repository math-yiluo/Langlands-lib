import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement

/-! # Local Whittaker functionals from a global Whittaker coefficient

In the proof of Corollary II.2.6 (§II.2, p. 127), Kazhdan and Patterson pass from part (a) of
Theorem II.2.5, a Whittaker coefficient of the residues `θ` that is not identically zero, to a
nonzero Whittaker functional on the local component `V₀(ω_v)`, using the factorization of the
representation `V_θ` (Theorem II.2.1). The Whittaker coefficient along the lifted unipotent radical
is a linear functional on `V_θ` that transforms under the local unipotent radical at `v` by the
component of the additive character at `v`; composed with an intertwining map from `V₀(ω_v)` to
`V_θ` it is a local Whittaker functional, and conjugation by the torus changes the additive
character.

This module states this passage for a space `W` of smooth metaplectic forms on the adelic cover
(`IsKPSmoothMetaplecticForm`, for the rational splitting `σ` and the character `ε`) that is
isotypic of type `V₀(ω_v)` at `v` in the sense of `KPThetaFiniteComponentStatement`. The forms are
left invariant under `σ` of the rational points, as the space `V_θ` of Kazhdan and Patterson is.
The Whittaker coefficient `borelWhittakerCoefficient` averages over chosen adelic representatives
of matrices over `𝔸_K / K`. Invariance under the lifted rational upper unipotent matrices, together
with the triviality of `ψ` on `K`, makes it independent of the choice; for a general continuous
function the averages can depend on the representatives. It defines

* `KPThetaLocalWhittakerProperties`: if, for every nontrivial continuous character `ψ` of `𝔸_K`
  trivial on `K`, some element of `W` has a Whittaker coefficient that is not identically zero, and
  `W` is isotypic of type `V₀(ω_v)` for every realization of `V₀(ω_v)`, then the spaces of Whittaker
  functionals on these realizations are nonzero (`KPFinitePlaceWhittakerRankSatisfies`);
* `KPThetaLocalWhittakerStatement`, the assertion for the number field covers of
  `KPThetaWhittakerCriteriaStatement`.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

open GlobalClassFieldTheory.Reciprocity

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
  [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- The kernel homomorphisms `ρ` are arbitrary here. Let `ω : kpPowerCenterPreimage D₀ c →* ℂˣ` be
a multiplicative homomorphism on the inverse image, under the projection of the cover, of the
diagonal subgroup `kpPowerCenterImage` (this inverse image is the subgroup `H̃_{n,𝔸} Z̃_𝔸` of
Kazhdan and Patterson), and `W` a space of
smooth metaplectic forms on the adelic cover for the lift `σ` of the rational points and the
character `ε` (`IsKPSmoothMetaplecticForm`). Suppose that for every nontrivial continuous character
`ψ` of `𝔸_K` trivial on `K` some `φ ∈ W` has a Whittaker coefficient `borelWhittakerCoefficient`,
for the lifts `kpNumberFieldUnipotentLiftFamily` of the unipotent radicals, that is not identically
zero. Let `v` be a finite place, `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ`
and `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs`. Suppose that `W`,
on which the local cover acts by right translation through `j_v`, is isotypic of type the image of
`I` (`IsRightTranslationIsotypic`) for every realization of `V₀(ω_v)` as in
`KPFinitePlaceWhittakerRankSatisfies`. Such a realization consists of local splitting data `D_v`
whose topology makes `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism; inducing data `P`
for `σ_v`, `D_v` and the faithful character `ε ∘ ι_v⁻¹` of `μ_n(K_v)`
(`kpFinitePlaceCoefficientCharacter`), such that `P.centralCharacter z = ω (j_v z)` for every `z`
in the centre of the covered torus with `j_v z ∈ kpPowerCenterPreimage D₀ c`; a lift `g` of the
longest permutation; a Haar measure `μ`; and an intertwiner `I` given by the standard integral.
Then every such realization has a nonzero space of `ψ_v`-Whittaker functionals for every
nontrivial additive character `ψ_v` of `K_v`. -/
def KPThetaLocalWhittakerProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ)),
    (∀ φ ∈ W, IsKPSmoothMetaplecticForm D₀ σ ε φ) →
    (∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
      ∃ φ ∈ W,
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
            (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) ψ φ) ≠ 0) →
    ∀ v : HeightOneSpectrum (𝓞 K),
    (∀ Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)),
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
        let U' := kpIntertwiningSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          Dv (kpFinitePlace_natCast_ne_zero v) g
        letI : MeasurableSpace U' := kpIntertwiningBorel
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
          (kpFinitePlace_natCast_ne_zero v) g
        ∀ μ : Measure U', μ.IsHaarMeasure →
        ∀ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
          HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I →
          IsRightTranslationIsotypic
            (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation
            (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs) W) →
    KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·)

end Properties

/-- **Local Whittaker functionals from a global Whittaker coefficient.** For the number field cover
of `GL_{r+1}(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson, with the data of
`KPThetaWhittakerCriteriaStatement`, its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPThetaLocalWhittakerProperties`: a space of smooth
metaplectic forms with Whittaker coefficients that are not identically zero, isotypic of type
`V₀(ω_v)` at a finite place `v`, yields nonzero local Whittaker functionals on `V₀(ω_v)`. -/
def KPThetaLocalWhittakerStatement : Prop :=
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
    KPThetaLocalWhittakerProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end Langlands.KazhdanPatterson
