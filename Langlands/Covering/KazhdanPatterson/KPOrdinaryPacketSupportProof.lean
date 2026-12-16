import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketSupportStatement
import Langlands.TraceFormula.GeneralLinearCanonicalCuspidalStrongMultiplicityOne
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments
set_option backward.isDefEq.respectTransparency false
open OperatorDeterminantSlice Filter Langlands.BaseChange
variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable [CompactSpace (AdeleQuotient K)] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "σ" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL

private theorem cusp_blocks (P : Submodule ℂ H) (hirr : IsIrreducibleSubrepresentation σ P)
    (hp : P ≤ Cusp) (z : W → Pair) (hz : OutsideEigen (K := K) P z) :
    ∃ R : CuspidalOperatorRealization K 1, KPHasIsobaricParameters (V := V)
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank R.isoClass))
      (fun w => Eigenvalues.ofTuple (z w)) := by
  classical
  obtain ⟨R,j,hj,_,hc,hi⟩ := generalLinearCanonicalCuspidalSummandRealization K 1 P hirr hp
  obtain ⟨A⟩ := DiscreteHeckeIsolation.exists_cuspidalSpectralPresentation.{0} K 1 R
  refine ⟨R, KPHasIsobaricParameters.iff_blocks.mpr ⟨1,
    fun _ => PositiveRankCuspidalClass.ofFixedRank R.isoClass, ?_, ?_⟩⟩
  · simp [IsobaricData.ofCuspidal]
  · refine ⟨fun _ => A.spectralSystem, fun _ => hasSpectralSystem_ofFixedRank K 1 R A, ?_⟩
    filter_upwards [A.spectralSystem.exceptional.eventually_cofinite_notMem] with v hv hV _
    rw [Fin.prod_univ_one]
    have he : Eigenvalues.ofTuple (z ⟨v,hV⟩) = A.spectralSystem.eigenvalues v hv := by
      let j₀ := j.intertwiningMap_of_isIntertwiningMap (R.realization.localRepresentation v)
        (canonicalL2LocalAction K 1 v) (hi v)
      have hj₀ (f : R.Space) : j₀ f ∈ P := by
        rw [← hc]
        exact (LinearMap.range j).le_topologicalClosure ⟨f, rfl⟩
      apply eq_of_standardHeckeScalar_eq (padicField v)
      intro i
      refine (kpSatakeEvaluation_spec (padicField v) _ i).symm.trans (Eq.symm ?_)
      exact standardHeckeScalar_eq_of_intertwiner (p := v) A hv j₀ hj P hj₀ i _
        ((hz ⟨v,hV⟩).2 _)
    rw [he]
    rfl

private theorem residual_blocks (P : Submodule ℂ H) (hirr : IsIrreducibleSubrepresentation σ P)
    (hp : ¬ P ≤ Cusp) (z : W → Pair) (hz : OutsideEigen (K := K) P z) :
    ∃ c : Fin 2 → PositiveRankCuspidalClass K, (∀ j, (c j).rank = 1) ∧
      KPIsobaricBlockProduct (V := V) c (fun w => Eigenvalues.ofTuple (z w)) := by
  obtain ⟨m,c,t,s,hm,hr,ht,he,hχ⟩ := generalLinearResidualHeckeCharacter K 1 P hirr hp
  have hm' : m ≤ 1 + 1 := calc
    m = ∑ _j : Fin m, 1 := by simp
    _ ≤ ∑ j, (c j).rank := Finset.sum_le_sum fun j _ => (c j).rank_pos
    _ = 1 + 1 := hr
  have h : m = 2 := by omega
  subst m
  refine ⟨c, ?_, t, ht, ?_⟩
  · rw [Fin.sum_univ_two] at hr
    have hpair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a + b = 2) :
        a = 1 ∧ b = 1 := by omega
    exact Fin.forall_fin_two.mpr (hpair _ _ (c 0).rank_pos (c 1).rank_pos hr)
  · filter_upwards [he, s.exceptional.eventually_cofinite_notMem] with v he' hv hV ht'
    have heq : Eigenvalues.ofTuple (z ⟨v,hV⟩) = s.eigenvalues v hv := by
      apply eq_of_standardHeckeScalar_eq (padicField v)
      intro i
      exact (kpSatakeEvaluation_spec (padicField v) _ i).symm.trans (hχ v hv _ (hz ⟨v,hV⟩) i)
    rw [heq]
    exact (he' ht' hv).symm.trans (SpectralSystem.finiteSum_eulerPolynomial t v ht')

open _root_.Polynomial in
private theorem ordinary_euler (z : Pair) :
    (Eigenvalues.ofTuple z).eulerPolynomial =
      1 - C (RankTwoMoments.trace z) * X + C (det z) * X ^ 2 := by
  rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_two, RankTwoMoments.trace, det,
    map_add, map_mul]
  ring

end RankTwoMoments

open RankTwoMoments Filter Langlands.BaseChange
set_option backward.isDefEq.respectTransparency false in
theorem kpOrdinaryPacketSupport : KPOrdinaryPacketSupportStatement := by
  classical
  intro K _ _ _ V W π G cusp A hA I x y hx s P D hD
  obtain ⟨j, hj⟩ := hD
  have hsame (i : s) (E : IsobaricData K)
      (he : KPHasIsobaricParameters (V := V) E (fun w => Eigenvalues.ofTuple (x i.val w))) :
      D = E := by
    apply hj.unique he
    refine Eventually.of_forall fun v hv hw => ?_
    have hi := i.property ⟨v, hw⟩
    have hj' := j.property ⟨v, hv⟩
    rw [ordinary_euler, ordinary_euler, hi.1, hi.2, hj'.1, hj'.2]
  have hirr (i : s) : IsIrreducibleSubrepresentation π (P i) := hA _ i.val.val.property
  by_cases h : ∃ i, P i ≤ cusp
  · left
    obtain ⟨i, hi⟩ := h
    obtain ⟨S, hS⟩ := cusp_blocks (P i) (hirr i) hi (x i.val) (hx i.val)
    have he := hsame i _ hS
    have hP (k : s) : P k = cuspidalRealizationClosure K 1 S := by
      by_contra hne
      obtain ⟨m, a, ha, hp⟩ := other_blocks S (P k) (hirr k) hne (x k.val) (hx k.val)
      exact ha ((hsame k _ hp.isobaric).symm.trans he)
    refine ⟨S, he, hP, fun B => ?_⟩
    rw [tsum_eq_single i, hP i]
    intro k hk
    exact (hk (Subtype.ext (Subtype.ext (Subtype.ext ((hP k).trans (hP i).symm))))).elim
  · right
    push Not at h
    obtain ⟨c, hr, hc⟩ := residual_blocks (P j) (hirr j) (h j) (x j.val) (hx j.val)
    exact ⟨h, c, hsame j _ hc.isobaric, hr⟩

end Langlands.KazhdanPatterson
