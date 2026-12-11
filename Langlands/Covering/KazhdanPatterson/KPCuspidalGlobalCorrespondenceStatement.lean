import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

/-! # Mezo's global metaplectic correspondence for cuspidal representations

The statement `KPCuspidalGlobalCorrespondenceStatement` of part (iii) of Theorem 13.1 of Mezo,
*Comparisons of general linear groups and their metaplectic coverings II*, for the number field
Kazhdan–Patterson cover of `GL_r`, `r ≥ 2`, at the finite places: when the order `n` of the cover
and its twist `c` satisfy Mezo's Assumption 1, a cuspidal automorphic representation of
`GL_r(𝔸_K)` that is spherical at the infinite places and metic at every finite place is the lift at
every finite place of a discrete automorphic representation of the cover, and every discrete
automorphic representation of the cover that lifts to it at almost all finite places is
equivalent to that one.

The module defines:

* `KPMezoAssumptionOne n r c`: Mezo's Assumption 1, `n` prime to `i` and to `i (1 + 2c) − 1` for
  `1 < i ≤ r`;
* `IsKPL2UnitarilyEquivalent ν hν V V'`: two closed subspaces of `L²` are equivalent unitary
  representations of the adelic cover.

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

/-- Assumption 1 of Mezo for the rank `r`, the order `n` of the cover and its twist `c`: for every
`1 < i ≤ r`, `n` is prime to `i` and to `i (1 + 2c) − 1`. -/
def KPMezoAssumptionOne (n r : ℕ) (c : ℤ) : Prop :=
  ∀ i : ℕ, 1 < i → i ≤ r →
    Nat.Coprime n i ∧ Int.gcd (n : ℤ) ((i : ℤ) * (1 + 2 * c) - 1) = 1

section Equivalence

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)

/-- The closed subspaces `V` and `V'` of `L²(Ã_G σ(GL_r(K)) \ G̃(𝔸_K))` are equivalent unitary
representations of the adelic cover: some linear isometric equivalence `T : V' ≃ V` commutes with
the right translations, `T(R(g) x) = R(g) (T x)` whenever `x` and `R(g) x` lie in `V'`. -/
def IsKPL2UnitarilyEquivalent (V V' : Submodule ℂ (Lp ℂ 2 ν)) : Prop :=
  ∃ T : V' ≃ₗᵢ[ℂ] V, ∀ (g : D.cocycle.Extension) (x y : V'),
    (y : Lp ℂ 2 ν) = kpL2RightTranslate ν hν g x →
      (T y : Lp ℂ 2 ν) = kpL2RightTranslate ν hν g (T x)

end Equivalence

/-- **Mezo, Theorem 13.1 (iii), at the finite places.** Let `K` be a number field containing the
`n`-th roots of unity, `r = r' + 1 ≥ 2`, and let `G̃(𝔸_K)` be the number field cover of Kazhdan and
Patterson with parameter `c` (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, kernel
homomorphisms sending the torus defects to the inverse symbol, `hcoeff`, local topologies making
the projections local homeomorphisms), with the rational lift
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. Assume Mezo's Assumption 1 for `n`, `r`
and `c` (`KPMezoAssumptionOne`). Fix an injective character `ε` of `μ_n(K)`, the continuous ring
isomorphisms `e_v` between the two models of the completion at each finite place `v` that are the
identity on `K`, and a nonzero finite right invariant measure `ν` on
`Ã_G σ(GL_r(K)) \ G̃(𝔸_K)`. Let `S` realize an irreducible cuspidal automorphic representation
`π` of `GL_r(𝔸_K)` trivial on the positive real scalars, spherical at the infinite places
(`IsCuspidalRealizationSphericalAtInfinity`) and metic at every finite place
(`IsKPMeticLocalComponent`). Then some discrete automorphic representation `V ⊆ L²` of the cover,
genuine for `ε`, lifts to `π` at every finite place (`IsKPFinitePlaceGlobalLift`), and every
discrete automorphic representation `V'` genuine for `ε` which lifts to `π` at almost all finite
places is equivalent to `V` (`IsKPL2UnitarilyEquivalent`). -/
def KPCuspidalGlobalCorrespondenceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ), KPMezoAssumptionOne n (r' + 1) c →
  ∀ (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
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
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∃ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V ∧
    (∀ v, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V) ∧
    ∀ V' : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V' →
      (∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V') →
      IsKPL2UnitarilyEquivalent ν hν V V'

end Langlands.KazhdanPatterson
