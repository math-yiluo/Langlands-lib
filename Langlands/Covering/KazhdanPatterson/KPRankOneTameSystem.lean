import Langlands.Covering.KazhdanPatterson.KPTameScalarSystem

/-! # Isobaric parameters for rank-one tame systems -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic Langlands.Unramified Filter
open Langlands.BaseChange Langlands.Correspondence
open GeneralLinear.Iwasawa (IsUniformizingElement)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- The single cuspidal block given by the Hecke character on `GL(1)`. -/
def kpRankOneHeckeDatum (χ : HeckeCharacter K) : IsobaricData K :=
  IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank (RankOneHecke.cuspidal χ).isoClass)

private theorem rankOne_eulerPolynomial (s : Eigenvalues 1) :
    s.eulerPolynomial = 1 - Polynomial.C (elementaryCoefficient s 1) * Polynomial.X := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective 1 s
  rw [Eigenvalues.eulerPolynomial_ofTuple, elementaryCoefficient_rank]
  simp [Eigenvalues.ofTuple, List.ofFn_succ]

/-- A rank-one family with the uniformizer values of `χ` as its top
coefficient at almost all places has the spectral system of `χ`. -/
theorem kpRankOneHeckeDatum_parameters (χ : HeckeCharacter K)
    {V : Finset (Global.FinitePlace K)} (p : {v // v ∉ V} → Eigenvalues 1)
    (hχ : ∀ᶠ v in cofinite, ∀ h : v ∉ V,
      kpTopCoefficientSystem p ⟨v,h⟩ = (χ.finiteUniformizerValue v : ℂ)) :
    KPHasIsobaricParameters (V := V) (kpRankOneHeckeDatum χ) p := by
  let S := RankOneHecke.cuspidal χ
  let P := RankOneHecke.presentation.{0,0} χ
  let s := P.spectralSystem
  let B := PositiveRankCuspidalClass.ofFixedRank S.isoClass
  have hB : PositiveRankCuspidalClass.HasSpectralSystem.{0,0} B s :=
    (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S s).mpr ⟨P, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : SpectralSystem (Global.FinitePlace K) (IsobaricData.ofCuspidal B).rank,
      s.SameEulerPolynomials t := by
    rw [IsobaricData.rank_ofCuspidal]
    exact ⟨s, SpectralSystem.sameEulerPolynomials_refl _⟩
  refine ⟨t, IsobaricData.hasSpectralSystem_ofCuspidal_of hB ht, ?_⟩
  filter_upwards [ht, hχ, s.exceptional.eventually_cofinite_notMem] with v heq hc hs hv ht'
  unfold kpTopCoefficientSystem at hc
  refine Eq.trans ?_ (heq hs ht')
  rw [rankOne_eulerPolynomial, hc hv]
  exact (RankOneHecke.presentation_eulerPolynomial.{0,0} χ v hs).symm

namespace KPTraceCoverData

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 1 c) (V : Finset (Global.FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- Every rank-one family agreeing almost everywhere with the tame
system of a genuine discrete summand has isobaric parameters. -/
theorem rankOneTameSystem_isobaric
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : W, (Fv w)ˣ) (hϖ : ∀ w : W, IsUniformizingElement (ValuativeRel.valuation (Fv w)) (ϖ w)) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∀ (U : Finset (Global.FinitePlace K)) (p : {v // v ∉ U} → Eigenvalues 1),
    (∀ᶠ v in cofinite, ∀ (hu : v ∉ U) (hv' : v ∉ V),
      (p ⟨v,hu⟩).eulerPolynomial = (C.tameSystem V hv ϖ hν X ⟨v,hv'⟩).eulerPolynomial) →
    ∃ D, KPHasIsobaricParameters (V := U) D p := by
  let := C.topology
  intro ν hν hfin X hX U p he
  obtain ⟨χ, _, hχ⟩ := C.exists_tameSystem_last V hv ϖ hϖ hν hX
  exact ⟨_, (kpRankOneHeckeDatum_parameters χ (V := V) _ hχ).of_eventually he⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
