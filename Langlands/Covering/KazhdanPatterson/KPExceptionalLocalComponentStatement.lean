import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement

/-! # Local components of exceptional quasicharacters are exceptional

Kazhdan and Patterson (§II.1, p. 113) call a quasicharacter `ω` of the adelic torus cover
exceptional when its root characters `ω_α^n` are the idele norm for the simple roots `α`; locally
(§I.2) a central character of the torus cover is exceptional when its root characters are the
normalized absolute value. Restricting the global condition to ideles supported at one finite place
`v` gives the local condition at `v`. `KPExceptionalLocalComponentStatement` asserts this for the
number field covers built from the Hilbert symbol of the Kazhdan–Patterson references: a central
character of the local torus cover at `v` that agrees, through the inclusion
`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, with a group homomorphism `ω` satisfying the
algebraic exceptional condition `IsKPAdelicExceptionalCharacter` is exceptional at the positive
simple roots. The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global NumberField IsDedekindDomain KTheory
open GeneralLinear (BlockShape)

open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

/-- Let `K` be a number field containing a primitive `n`-th root of unity and consider the adelic
cocycle data `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` built with the
Hilbert symbol of the Kazhdan–Patterson references, the kernel homomorphisms `ρ` sending the torus
defects to the inverse place pairings (`hcoeff`). Let `ω : kpPowerCenterPreimage D c →* ℂˣ` be a
group homomorphism satisfying the exceptional condition `IsKPAdelicExceptionalCharacter`, `v` a
finite place and `χ` a
character of the centre of the covered torus of the local cover
`σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` such that `χ(z) = ω(j_v z)` whenever
`j_v z ∈ kpPowerCenterPreimage D c`, for the inclusion
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. Then `χ` is exceptional for `σ_v` and the
pairing `WeilHilbertSymbol.kpFinitePlaceHilbertPairing` (`IsKPExceptionalCharacter`). -/
def KPExceptionalLocalComponentStatement : Prop :=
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
    (hs : ∀ v (x : J v), (s v x).right = x.val),
    (∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹) →
    ∀ ω : kpPowerCenterPreimage (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        c →* ℂˣ,
      IsKPAdelicExceptionalCharacter (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        c ω →
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (χ : Subgroup.center (leviPreimage (BlockShape.singletons r)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)) →* ℂˣ),
      (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
        (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
          kpPowerCenterPreimage
            (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c),
        χ z = ω ⟨_, hz⟩) →
      ∀ hσv, IsKPExceptionalCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v)
        hσv χ

end Langlands.KazhdanPatterson
