import Langlands.Covering.KazhdanPatterson.KPOrdinaryDiscreteExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySupport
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
local notation "Disc" => discreteSpectrum K GLG hGL

/-- Attach isobaric data without singling out any cuspidal summand. -/
theorem outsideEigen_isobaric (P : Submodule ℂ H) (hirr : IsIrreducibleSubrepresentation σ P)
    (z : W → Pair) (hz : OutsideEigen (K := K) P z) :
    ∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D (fun w => Eigenvalues.ofTuple (z w)) := by
  suffices ∃ (m : ℕ) (a : Fin m → PositiveRankCuspidalClass K),
      KPIsobaricBlockProduct (V := V) a (fun w => Eigenvalues.ofTuple (z w)) by
    obtain ⟨_,a,ha⟩ := this
    exact ⟨_,ha.isobaric⟩
  by_cases hp : P ≤ Cusp
  · obtain ⟨R,j,hj,_,hc,hi⟩ := generalLinearCanonicalCuspidalSummandRealization K 1 P hirr hp
    obtain ⟨A⟩ := DiscreteHeckeIsolation.exists_cuspidalSpectralPresentation.{0} K 1 R
    refine ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank R.isoClass,
      fun _ => A.spectralSystem, fun _ => hasSpectralSystem_ofFixedRank K 1 R A, ?_⟩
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
  · obtain ⟨m,c,t,s,_,_,ht,he,hχ⟩ := generalLinearResidualHeckeCharacter K 1 P hirr hp
    refine ⟨m,c,t,ht,?_⟩
    filter_upwards [he, s.exceptional.eventually_cofinite_notMem] with v he' hv hV ht'
    have heq : Eigenvalues.ofTuple (z ⟨v,hV⟩) = s.eigenvalues v hv := by
      apply eq_of_standardHeckeScalar_eq (padicField v)
      intro i
      exact (kpSatakeEvaluation_spec (padicField v) _ i).symm.trans (hχ v hv _ (hz ⟨v,hV⟩) i)
    rw [heq]
    exact (he' ht' hv).symm.trans (SpectralSystem.finiteSum_eulerPolynomial t v ht')

private theorem packetComap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Submodule ℂ E) [CompleteSpace D] (A : Set (Submodule ℂ E))
    [∀ i : A, CompleteSpace (i.val.comap D.subtype)]
    (ho : A.Pairwise (fun P Q => P ⟂ Q)) (ht : (sSup A).topologicalClosure = D) :
    IsHilbertSum ℂ (fun i : A => i.val.comap D.subtype)
      (fun i => (i.val.comap D.subtype).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr fun i j hij => ?_) ?_
  · have hh := ho i.property j.property (fun e => hij (Subtype.ext e))
    exact fun _ hx _ hy => hh hx _ hy
  · let Q := (⨆ i : A, i.val.comap D.subtype).topologicalClosure
    have hc : IsClosed (Q.map D.subtype : Set E) := by
      rw [Submodule.map_coe]
      have hd : IsClosed (D : Set E) := ht ▸ (Submodule.isClosed_topologicalClosure (sSup A))
      exact hd.isClosedEmbedding_subtypeVal.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
    have he : D ≤ Q.map D.subtype := by
      conv_lhs => rw [← ht]
      apply Submodule.topologicalClosure_minimal _ _ hc
      apply sSup_le
      intro P hp x hx
      have hxD : x ∈ D := ht ▸ Submodule.le_topologicalClosure _ (le_sSup hp hx)
      exact ⟨⟨x, hxD⟩, Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (⟨P,hp⟩ : A) hx), rfl⟩
    intro x _
    obtain ⟨y,hy,heq⟩ := he x.property
    exact (show y = x from Subtype.ext heq) ▸ hy

omit [CompactSpace (AdeleQuotient K)] in
/-- Unconditional trace sum over the full orthogonal decomposition. -/
theorem ordinaryCoeff_hasSum (A : Set (Submodule ℂ H))
    (hc : ∀ i : A, IsIrreducibleSubrepresentation σ i.val)
    [∀ i : A, CompleteSpace i.val]
    (ho : A.Pairwise (fun P Q => P ⟂ Q)) (ht : (sSup A).topologicalClosure = Disc)
    (B : H →L[ℂ] H) (hB : IsTraceClass (ordinaryDiscrete (K := K) B)) :
    HasSum (fun i : A => ordinaryCoeff (K := K) i.val B)
      (operatorTrace (ordinaryDiscrete (K := K) B)) := by
  have hle (i : A) : i.val ≤ Disc := by
    rw [← ht]
    exact (le_sSup i.property).trans (Submodule.le_topologicalClosure _)
  let : ∀ i : A, CompleteSpace (i.val.comap (Disc).subtype) := fun i =>
    ((hc i).1.preimage (Disc).subtypeL.continuous).completeSpace_coe
  rw [traceDisc]
  exact (hilbertSum_trace_hasSum_comap (E := ↥H) Disc (fun i : A => i.val) hle
    (packetComap Disc A ho ht) B ((tcDisc (K := K) B).mp hB)).2

end RankTwoMoments

open RankTwoMoments

/-- Discrete expansion with no distinguished ordinary constituent. -/
theorem kpOrdinaryDiscreteExpansion : KPOrdinaryDiscreteExpansionStatement := by
  classical
  intro K _ _ _ V W π A hA ho hd I
  have hc (i : A) := hA i.val i.property
  let : ∀ i : A, CompleteSpace i.val := fun i => (hc i).1.completeSpace_coe
  choose z hz hb using fun i : I => exists_outsideEigen (K := K) (hc i.val) i.property
  refine ⟨z, fun i => ⟨hz i, outsideEigen_isobaric _ (hc i.val) (z i) (hz i)⟩, ?_⟩
  intro B hf hB
  refine ⟨⟨ordinaryBound V, fun i _ => hb i⟩, fun l => ?_⟩
  let T := ordinaryWordOperator (K := K) V l * B
  have hs := ordinaryCoeff_hasSum (K := K) A hc ho hd T (discrete_word_traceClass (K := K) B hB l)
  have he : Function.Injective (fun i : I => i.val) := Subtype.val_injective
  have h : HasSum (fun i : I => ordinaryCoeff (K := K) i.val.val T)
      (operatorTrace (ordinaryDiscrete (K := K) T)) := by
    refine (he.hasSum_iff ?_).mpr hs
    intro i hn
    have hns : ¬ OutsideSpherical (K := K) V i.val := fun h => hn ⟨⟨i,h⟩,rfl⟩
    exact (coeff_word (K := K) i.val (hc i) B hf l (fun _ => 1) (fun h => (hns h).elim)).trans
      (by rw [coeff_zero (K := K) i.val (hc i) B hf hns,mul_zero])
  refine h.congr_fun fun i => ?_
  have heq : kpDiscreteTraceWeight A B i.val.val = ordinaryCoeff (K := K) i.val.val B :=
    dite_eq_left (And.intro i.val.property (hc i.val).1)
  simp only [heq]
  exact (coeff_word (K := K) i.val.val (hc i.val) B hf l (z i) (fun _ => hz i)).symm

end Langlands.KazhdanPatterson
