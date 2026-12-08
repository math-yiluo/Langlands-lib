import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement

/-! # Exceptional quasicharacters with a prescribed local component

To deduce Corollary II.2.6 from Theorem II.2.5, Kazhdan and Patterson (§II.2, p. 127) realize a
local exceptional representation of the cover of `GL_r(K_v)` as the local component at a finite
place `v` of the exceptional representation attached to an exceptional quasicharacter `ω` of the
adelic torus cover over the number field `K`. They take the existence of such an `ω` for granted.

This module states it for the number field covers built from the Hilbert symbol of the
Kazhdan–Patterson references, in the formulation of `KPThetaFiniteComponentStatement`. It defines

* `KPExceptionalGlobalizationProperties`: for every finite place `v`, local splitting data `D_v`
  whose topology makes `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism and inducing
  data `P` for the local cover with an exceptional central character, there is an exceptional
  quasicharacter `ω` of `kpPowerCenterPreimage` extending `ε`, with a real exponent, whose
  restriction through the inclusion `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` of the local
  cover is the central character of `P`;
* `KPExceptionalGlobalizationStatement`, the assertion for every such cover.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField IsDedekindDomain KTheory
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
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- Every local exceptional central character at a finite place is the local component of a
global exceptional quasicharacter. Let `v` be a finite place, `D_v` local splitting data for the
local cover `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` whose topology makes the
isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the factor at `v` of the adelic cover
a homeomorphism, and `P` inducing data for `σ_v`, with the faithful character `ε ∘ ι_v⁻¹` of
`μ_n(K_v)`, whose central character is exceptional (`IsKPExceptionalCharacter`, for the pairing
`WeilHilbertSymbol.kpFinitePlaceHilbertPairing`). Then there are a quasicharacter `ω` of
`kpPowerCenterPreimage` and a real exponent `λ` such that `ω` is a quasicharacter of Kazhdan and
Patterson extending `ε` (`IsKPEisensteinCharacter`), with exponent `λ`
(`IsKPEisensteinExponent`), exceptional (`IsKPAdelicExceptionalCharacter`), and agreeing with the
central character of `P` through the inclusion `j_v`
(`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`): `P(z) = ω(j_v z)` for each `z` in the centre
of the covered torus with `j_v z ∈ kpPowerCenterPreimage`. -/
def KPExceptionalGlobalizationProperties : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))),
    @IsHomeomorph _ _ _ Dv.topology (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) →
  ∀ (P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε)) hσv,
    IsKPExceptionalCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v) hσv
      P.centralCharacter →
    ∃ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D₀ c σ ε ω ∧ IsKPEisensteinExponent D₀ c ω l ∧
        IsKPAdelicExceptionalCharacter D₀ c ω ∧
        ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
          (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
              kpPowerCenterPreimage D₀ c),
          P.centralCharacter z = ω ⟨_, hz⟩

end Properties

/-- **Globalization of exceptional central characters.** For the number field cover of `GL_r(𝔸_K)`
built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, topologies on the local factors for
which they are topological groups with open lifted levels at almost all places and local
homeomorphisms to the linear groups, and the rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, and for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPExceptionalGlobalizationProperties`: every exceptional
central character of the local cover at a finite place, compatible with `ε`, is the local component
of an exceptional quasicharacter of Kazhdan and Patterson extending `ε`. -/
def KPExceptionalGlobalizationStatement : Prop :=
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
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
    ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPExceptionalGlobalizationProperties hζ c hc ρ hJ s hs
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hε

end Langlands.KazhdanPatterson
