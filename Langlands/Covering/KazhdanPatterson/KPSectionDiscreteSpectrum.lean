import Langlands.Covering.KazhdanPatterson.KPTraceDiscreteRange
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.TraceFormula.RestrictedTensor.LocalOperator
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum

/-! # A common discrete spectrum inside an invariant subspace -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Analysis Analysis.OperatorIdeals TraceFormula TraceFormula.RestrictedTensor
open _root_.MeasureTheory

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : Representation ℂ G H) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (M : Submodule ℂ H)

/-- A single orthogonal family inside `M` captures the ranges of all compact
operators into `M` that commute with invariant projections. -/
def IsSectionSpectrum (B : Set (Submodule ℂ H)) : Prop :=
  (∀ W ∈ B, IsIrreducibleSubrepresentation π W) ∧ B.Pairwise (fun W W' => W ⟂ W') ∧
    (sSup B).topologicalClosure ≤ M ∧
    ∀ T : H →L[ℂ] H, IsCompactOperator T → CommutesWithInvariantProjections π T →
      (∀ x, T x ∈ M) → ∀ x, T x ∈ (sSup B).topologicalClosure

include hn in
theorem exists_sectionSpectrum (hc : IsClosed (M : Set H)) (hi : ∀ g, ∀ x ∈ M, π g x ∈ M) :
    ∃ B, IsSectionSpectrum π M B := by
  obtain ⟨A,ha,ho,hd⟩ := exists_orthogonal_irreducible_family π hn
  let B := {W ∈ A | W ≤ M}
  refine ⟨B,fun W h => ha W h.1,ho.mono (fun _ h => h.1),
    Submodule.topologicalClosure_minimal _ (sSup_le fun _ h => h.2) hc,?_⟩
  intro T ht hp hm x
  let Q := (sSup B).topologicalClosure
  let U := Q.comap T.toLinearMap
  have hu : IsClosed (U : Set H) := (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  have hdU : discretePart π ≤ U := by
    rw [← hd]
    apply Submodule.topologicalClosure_minimal _ _ hu
    apply sSup_le
    intro W hW v hv
    have hw := ha W hW
    have : CompleteSpace W := hw.1.completeSpace_coe
    have he : W.starProjection (T v) = T (W.starProjection v) :=
      DFunLike.congr_fun (hp W hw.2.2.1) v
    have hmem : T v ∈ W ⊓ M := by
      refine ⟨W.starProjection_eq_self_iff.mp ?_,hm v⟩
      rw [he,W.starProjection_eq_self_iff.mpr hv]
    change T v ∈ Q
    rcases hw.2.2.2 (W ⊓ M) inf_le_left (hw.1.inter hc)
        (fun g u h => ⟨hw.2.2.1 g u h.1,hi g u h.2⟩) with hz|hle
    · rw [hz,Submodule.mem_bot] at hmem
      rw [hmem]
      exact Q.zero_mem
    · have hb : W ∈ B := ⟨hW,inf_eq_left.mp hle⟩
      exact (sSup B).le_topologicalClosure (le_sSup hb hmem.1)
  let D := discretePart π
  have : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have he : D.starProjection (T x) = T (D.starProjection x) :=
    DFunLike.congr_fun (hp D (discretePart_invariant π hn)) x
  rw [D.starProjection_eq_self_iff.mpr (hp.mem_discretePart hn ht x)] at he
  rw [he]
  exact hdU (D.starProjection_apply_mem x)

variable {π M} {B : Set (Submodule ℂ H)}

omit [CompleteSpace H] in
theorem IsSectionSpectrum.invariant (h : IsSectionSpectrum π M B) (hn : ∀ g x, ‖π g x‖ = ‖x‖) :
    ∀ g, ∀ x ∈ (sSup B).topologicalClosure, π g x ∈ (sSup B).topologicalClosure :=
  topologicalClosure_sSup_invariant π hn B fun W hw => (h.1 W hw).2.2.1

theorem IsSectionSpectrum.integral (h : IsSectionSpectrum π M B) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    {T : H →L[ℂ] H} (ht : IsTraceClass T) (hm : ∀ x, T x ∈ M)
    {Y : Type*} [MeasurableSpace Y] (dg : Measure Y) (k : Y → ℂ) (j : Y → G)
    (he : ∀ x, T x = ∫ y, k y • π (j y) x ∂dg) : ∀ x, T x ∈ (sSup B).topologicalClosure := by
  refine h.2.2.2 T ?_ (commutesWithInvariantProjections_integral hn dg j k he) hm
  obtain ⟨A,C,hA,_,ha⟩ := traceClassFactorization H T ht
  rw [ha]
  exact (hilbertSchmidtCompact H H A hA).comp_clm C

variable (D : Submodule ℂ H) [CompleteSpace D]

omit [CompleteSpace H] in
/-- Realize the orthogonal summands inside the closed space that they span. -/
theorem subspace_hilbertSum {I : Type*} (W : I → Submodule ℂ H)
    [∀ i, CompleteSpace ((W i).comap D.subtype)] (ho : Pairwise fun i j => W i ⟂ W j)
    (ht : (⨆ i, W i).topologicalClosure = D) :
    IsHilbertSum ℂ (fun i => (W i).comap D.subtype) (fun i => ((W i).comap D.subtype).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr fun i j hij => ?_) ?_
  · exact fun _ hx _ hy => ho hij hx _ hy
  let Q := (⨆ i, (W i).comap D.subtype).topologicalClosure
  have hc : IsClosed (Q.map D.subtype : Set H) := by
    rw [Submodule.map_coe]
    have hd : IsClosed (D : Set H) := ht ▸ (Submodule.isClosed_topologicalClosure _)
    exact hd.isClosedEmbedding_subtypeVal.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
  have he : D ≤ Q.map D.subtype := by
    conv_lhs => rw [← ht]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i x hx => ?_) hc
    have hxD : x ∈ D := ht ▸ Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i hx)
    exact ⟨⟨x,hxD⟩,Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i hx),rfl⟩
  intro x _
  obtain ⟨y,hy,heq⟩ := he x.property
  exact (show y = x from Subtype.ext heq) ▸ hy

omit [CompleteSpace H] in
theorem IsSectionSpectrum.hilbertSum (h : IsSectionSpectrum π M B)
    [CompleteSpace (sSup B).topologicalClosure]
    [∀ i : B, CompleteSpace (i.val.comap (sSup B).topologicalClosure.subtype)] :
    IsHilbertSum ℂ (fun i : B => i.val.comap (sSup B).topologicalClosure.subtype)
      (fun i => (i.val.comap (sSup B).topologicalClosure.subtype).subtypeₗᵢ) := by
  exact subspace_hilbertSum _ (fun i : B => i.val)
    (fun i j hij => h.2.1 i.property j.property (fun e => hij (Subtype.ext e)))
    (by rw [← sSup_eq_iSup'])

section Occurrences
variable (W : Submodule ℂ H)
  {Y : Type*} [Group Y] (R : G →* (W →L[ℂ] W))
  (R' : G →* (W.comap D.subtype →L[ℂ] W.comap D.subtype)) (j : Y →* G)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Y V)

omit [CompleteSpace H] [CompleteSpace D] in
/-- Changing the ambient Hilbert space does not change separation when both
realizations of the summand induce the same action on its vectors. -/
theorem occurrences_comap (hw : W ≤ D) (hs : OccurrencesSeparate R j ρ)
    (he : ∀ y (x : W) (x' : W.comap D.subtype), x.val = x'.val.val →
      (R (j y) x).val = (R' (j y) x').val.val) :
    OccurrencesSeparate (E := ↥(W.comap D.subtype)) R' j ρ := by
  let e : W ≃ₗᵢ[ℂ] W.comap D.subtype :=
    { toFun := fun x => ⟨⟨x,hw x.property⟩,x.property⟩
      invFun := fun x => ⟨x.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  intro B B' h
  let p := e.symm.toLinearIsometry.toContinuousLinearMap
  let q := e.toLinearIsometry.toContinuousLinearMap
  have hh : p ∘L B ∘L q = p ∘L B' ∘L q := by
    apply hs
    intro J hJ v
    have hJ' : IsOccurrence (E := ↥(W.comap D.subtype)) R' j ρ (q.toLinearMap.comp J) := by
      intro y x
      change e (J (ρ y x)) = R' (j y) (e (J x))
      rw [hJ y x]
      exact Subtype.ext (Subtype.ext (he y (J x) (e (J x)) rfl))
    exact congrArg p (h _ hJ' v)
  ext1 x
  obtain ⟨u,rfl⟩ := e.surjective x
  exact e.symm.injective (DFunLike.congr_fun hh u)
end Occurrences

end Langlands.KazhdanPatterson.KPArchRadial
