import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySupport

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


private theorem hilbert_comap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

private theorem split_sum {I : Type*} (i : I) (s : Set I) (hi : i ∉ s)
    (f : I → ℂ) (hf : ∀ j, j ≠ i → j ∉ s → f j = 0) {b : ℂ} (h : HasSum f b) :
    HasSum (fun j : s => f j.val) (b - f i) := by
  classical
  apply hasSum_subtype_iff_indicator.mpr
  refine (h.sub (hasSum_ite_eq i (f i))).congr_fun fun j => ?_
  by_cases hj : j = i
  · subst j
    simp [hi]
  by_cases hm : j ∈ s
  · simp [Set.indicator_of_mem hm, hj]
  · simp [Set.indicator_of_notMem hm, hj, hf j hj hm]


variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1
local notation "σ" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
local notation "Disc" => discreteSpectrum K GLG hGL

private theorem discrete_sum (A : Set (Submodule ℂ H))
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
    (hilbert_comap Disc A ho ht) B ((tcDisc (K := K) B).mp hB)).2

end RankTwoMoments

open RankTwoMoments

/-- The ordinary discrete spectral expansion on all mixed words. -/
theorem kpRankTwoOrdinaryMoments : KPRankTwoOrdinaryMomentsStatement := by
  classical
  intro K _ _ _ S hS t ht
  let : CompleteSpace (cuspidalRealizationClosure K 1 S) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  intro V hV
  let W := {v // v ∉ V}
  let sig := canonicalAction K 1
  have hirr := DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure K 1 S hS
  obtain ⟨A,hmem,hA,ho,hD⟩ := exists_orthogonal_irreducible_family_mem (E := ↥(CanonicalL2 K 1))
    sig (norm_canonicalL2RightAction (isConnectedReductive_generalLinear K (Fin (1 + 1)))) hirr
  let i : A := ⟨cuspidalRealizationClosure K 1 S, hmem⟩
  have hc (j : A) := hA j.val j.property
  let : ∀ j : A, CompleteSpace j.val := fun j => (hc j).1.completeSpace_coe
  let J := {j : A | j ≠ i ∧ OutsideSpherical (K := K) V j.val}
  have hz (j : J) := exists_outsideEigen (K := K) (hc j.val) j.property.2
  choose z he hb using hz
  have hy (w : W) := Eigenvalues.ofTuple_surjective 2
    (t.eigenvalues w.val (fun hw => w.property (hV hw)))
  choose y hy using hy
  have hye : ∀ w : W, ∀ h : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val h :=
    fun w _ => hy w
  refine ⟨↥J,z,y,ordinaryBound V,hb,hye,?_,?_⟩
  · intro j
    exact other_blocks S j.val.val (hc j.val) (fun h => j.property.1 (Subtype.ext h)) (z j) (he j)
  intro B hf hB
  let f (X : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1) (j : A) := ordinaryCoeff (K := K) j.val X
  have hsum := discrete_sum (K := K) A hc ho hD B hB
  refine ⟨fun j : J => f B j.val, hsum.summable.subtype J, ?_⟩
  intro l
  let X := ordinaryWordOperator (K := K) V l * B
  have hl := discrete_sum (K := K) A hc ho hD X (discrete_word_traceClass (K := K) B hB l)
  have hzero (j : A) (hj : j ≠ i) (hm : j ∉ J) : f X j = 0 := by
    have hn : ¬ OutsideSpherical (K := K) V j.val := fun hs => hm ⟨hj, hs⟩
    exact (coeff_word (K := K) j.val (hc j) B hf l y (fun hs => (hn hs).elim)).trans
      (by rw [coeff_zero (K := K) j.val (hc j) B hf hn, mul_zero])
  have hs := split_sum i J (fun h => h.1 rfl) (f X) hzero hl
  have hs' : HasSum (fun j : J => word l (z j) * f B j.val)
      (operatorTrace (ordinaryDiscrete (K := K) X) - f X i) :=
    hs.congr_fun fun j => (coeff_word (K := K) j.val.val (hc j.val) B hf l (z j) (fun _ => he j)).symm
  have hi : f X i = word l y * operatorTrace (kpLinearCompression K 1 B ⟨S, hS⟩) :=
    coeff_word (K := K) (cuspidalRealizationClosure K 1 S) hirr B hf l y
      (distinguished_eigen S hS t ht hV y hye)
  refine ⟨hs'.summable, ?_⟩
  exact (sub_eq_iff_eq_add'.mp hs'.tsum_eq.symm) |>.trans
    (congrArg (· + ∑' j : J, word l (z j) * f B j.val) hi)

end Langlands.KazhdanPatterson
