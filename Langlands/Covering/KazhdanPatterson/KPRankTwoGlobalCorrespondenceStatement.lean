import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

/-! # Flicker's global metaplectic correspondence for the cover of `GL_2`

The statement `KPRankTwoGlobalCorrespondenceStatement` of the global Theorem of §5.3 of Flicker,
*Automorphic forms on covering groups of GL(2)*, with part (a) of its Corollary, for the number
field Kazhdan–Patterson cover of `GL_2` with twist `0`, at the finite places and for cuspidal
representations of `GL_2(𝔸_K)`: a cuspidal automorphic representation of `GL_2(𝔸_K)` that is
spherical at the infinite places and metic at every finite place is the lift at every finite
place of a discrete automorphic representation of the cover, and every discrete automorphic
representation of the cover that lifts to it at almost all finite places is that one.

The statement is not proved here. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- **Flicker, the global Theorem of §5.3 and part (a) of its Corollary, for cuspidal
representations of `GL_2`, at the finite places.** Let `K` be a number field containing the
`n`-th roots of unity and let `G̃(𝔸_K)` be the number field cover of `GL_2` of Kazhdan and
Patterson with twist `0` (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, kernel
homomorphisms sending the torus defects to the inverse symbol, `hcoeff`, local topologies making
the projections local homeomorphisms), with the rational lift
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. Fix an injective character `ε` of
`μ_n(K)`, the continuous ring isomorphisms `e_v` between the two models of the completion at each
finite place `v` that are the identity on `K`, and a nonzero finite right invariant measure `ν`
on `Ã_G σ(GL_2(K)) \ G̃(𝔸_K)`. Let `S` realize an irreducible cuspidal automorphic representation
`π` of `GL_2(𝔸_K)` trivial on the positive real scalars, spherical at the infinite places
(`IsCuspidalRealizationSphericalAtInfinity`) and metic at every finite place
(`IsKPMeticLocalComponent`). Then some discrete automorphic representation `V ⊆ L²` of the cover,
genuine for `ε`, lifts to `π` at every finite place (`IsKPFinitePlaceGlobalLift`), and every
discrete automorphic representation `V'` genuine for `ε` which lifts to `π` at almost all finite
places equals `V`. -/
def KPRankTwoGlobalCorrespondenceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K 1, CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∃ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V ∧
    (∀ v, IsKPFinitePlaceGlobalLift hζ v 0 hc ρ hJ s hs ε hε e ν hν S V) ∧
    ∀ V' : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V' →
      (∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v 0 hc ρ hJ s hs ε hε e ν hν S V') →
      V' = V

end Langlands.KazhdanPatterson
