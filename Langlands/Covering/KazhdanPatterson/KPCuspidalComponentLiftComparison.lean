import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Automorphic.CuspidalCommonLocalSupport
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Character.WeightedTest

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity MeasureTheory MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Irreducible local components of the same cuspidal realization are equivalent
on the absolute-value completion when compared through the same field identification. -/
def KPCuspidalComponentEquivalenceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (r : ℕ) (S : CuspidalOperatorRealization K r) (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion) V)
    (σ : Representation ℂ (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    π.IsIrreducible → σ.IsIrreducible →
    IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map ev.toRingHom)) →
    IsCuspidalRealizationLocalComponent S v (σ.comp (Matrix.GeneralLinearGroup.map ev.toRingHom)) →
    Nonempty (π.Equiv σ)

private theorem equiv_of_pullback {G H V W U : Type} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ H V) (σ : Representation ℂ H W) (τ : Representation ℂ G U)
    (a : G →* H) (ha : Function.Surjective a) (hi : π.IsIrreducible) (hj : σ.IsIrreducible)
    (hπ : CompactSplitting.isotypicPart (π.comp a) τ = ⊤)
    (hσ : CompactSplitting.isotypicPart (σ.comp a) τ = ⊤)
    (f : Representation.IntertwiningMap (π.comp a) τ) (hf : f.toLinearMap ≠ 0) :
    Nonempty (π.Equiv σ) := by
  have := Induction.isIrreducible_comp_of_surjective π a ha hi
  have := Induction.isIrreducible_comp_of_surjective σ a ha hj
  have : Nontrivial U := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hf
    exact ⟨f x, 0, hx⟩
  obtain ⟨e⟩ := CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial
    (π.comp a) (σ.comp a) τ hπ hσ
  refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := ha y
  exact e.isIntertwining' x

attribute [local instance] localRealizationRationalAddCommGroup
  localRealizationContinuousAddCommGroup localRealizationSmoothAddCommGroup
  localRealizationFormsAddCommGroup

local instance comparisonStable {K : Type} [Field K] [NumberField K] {n : ℕ} :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _

local instance comparisonSpace {K : Type} [Field K] [NumberField K] {n : ℕ}
    (S : OperatorRealization K n) : AddCommGroup S.Space := Submodule.addCommGroup _

theorem kpCuspidalComponentEquivalence : KPCuspidalComponentEquivalenceStatement := by
  rintro K _ _ _ r S v ev V W _ _ _ _ π σ hi hj ⟨⟨f, hf⟩, hπ⟩ ⟨_, hσ⟩
  refine equiv_of_pullback π σ (S.realization.localRepresentation v)
    (Matrix.GeneralLinearGroup.map ev.toRingHom) ?_ hi hj hπ hσ f hf
  intro g
  refine ⟨Matrix.GeneralLinearGroup.map ev.symm.toRingHom g, ?_⟩
  ext i j
  simp

set_option maxHeartbeats 1300000 in
/-- If the local lift relation is injective over equivalent linear representations,
two lifts of components of the same cusp have equal distributions for any common
Haar measure. The splitting data need only give the same topology. -/
theorem kpCuspidalComponentLiftDistribution_eq
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {r : ℕ} (S : CuspidalOperatorRealization K r) (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) :
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    ∀ {n : ℕ} {hn : (n : F) ≠ 0}
      {C : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
      {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
      {D D' : LocalSplitData (projection (C.pointwiseMul (determinantTwist H c)))}
      {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
      {V W U U' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
      {π : Representation ℂ (GeneralLinear (r + 1) F) V}
      {σ : Representation ℂ (GeneralLinear (r + 1) F) W}
      {ρ : Representation ℂ (C.pointwiseMul (determinantTwist H c)).Extension U}
      {ρ' : Representation ℂ (C.pointwiseMul (determinantTwist H c)).Extension U'},
      IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map ev.toRingHom)) →
      IsCuspidalRealizationLocalComponent S v (σ.comp (Matrix.GeneralLinearGroup.map ev.toRingHom)) →
      IsKPCharacterLift hn C H c D ε ρ π → IsKPCharacterLift hn C H c D' ε ρ' σ →
      D'.topology = D.topology →
      (IsKPCharacterLift hn C H c D ε ρ π → IsKPCharacterLift hn C H c D ε ρ' σ →
        Nonempty (π.Equiv σ) → Nonempty (ρ.Equiv ρ')) →
      let G := (C.pointwiseMul (determinantTwist H c)).Extension
      letI := D.topology
      haveI := D.isTopologicalGroup
      haveI := D.t2Space
      haveI := D.locallyCompactSpace
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
      haveI := D.totallyDisconnectedSpace
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        (hρ : IsAdmissible ρ) (hρ' : IsAdmissible ρ'),
        Character.distribution μ ρ hρ = Character.distribution μ ρ' hρ' := by
  intro F n hn C H c D D' ε V W U U' _ _ _ _ _ _ _ _ π σ ρ ρ' hπ hσ hl hl' ht hinj
  have he := kpCuspidalComponentEquivalence K r S v ev V W π σ hl.2.2.1 hl'.2.2.1 hπ hσ
  have hs : IsKPCharacterLift hn C H c D ε ρ' σ := by
    unfold IsKPCharacterLift at hl' ⊢
    convert hl' using 1
    all_goals repeat' first | exact ht.symm | congr! 1
  obtain ⟨e⟩ := hinj hl hs he
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  have := D.totallyDisconnectedSpace
  intro G m b μ hμ hρ hρ'
  exact Character.distribution_eq_of_equiv μ hρ hρ' e

end Langlands.KazhdanPatterson
