import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 1200000 in
/-- The lifted-level invariants of an irreducible admissible genuine
representation at a tame finite place have dimension at most one. -/
def KPDiscreteSphericalLineStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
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
    (_hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)), Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n →
  let A := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm
  let L := (A.liftedLevel (.inl v)).map e.toMonoidHom
  ∀ (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion))
    (U : Type) [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension U),
    letI := D.topology
    π.IsIrreducible → IsAdmissible π →
    (∀ a x, π (inl _ a) x = (ε.val a : ℂ) • x) →
    Module.finrank ℂ (fixedVectors π L) ≤ 1

end Langlands.KazhdanPatterson
