import Langlands.Endoscopy.CoTempered.MixedArtinRows

/-! # Cuspidal columns of a swapped tempered parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData BlockLift
open Langlands.Classification.SegmentCenter
universe u t l
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

section Columns
variable {K : PadicField.{u} p} {T : K.TopologicalData}

/-- Replace each segment by its members as one-point segments, retaining multiplicities. -/
def columnLabel : T.Multisegment.{max u l,u} →+ T.Multisegment.{max u l,u} where
  toFun M := M.cuspidalContent.map T.singletonSegment
  map_zero' := by simp
  map_add' M N := by rw [Multisegment.cuspidalContent_add, Multiset.map_add]

theorem columnLabel_content (M : T.Multisegment.{max u l,u}) :
    (columnLabel M).cuspidalContent = M.cuspidalContent := by
  change Multisegment.cuspidalContent (M.cuspidalContent.map T.singletonSegment) = _
  generalize M.cuspidalContent = S
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ρ S ih =>
    rw [Multiset.map_cons, Multisegment.cuspidalContent_cons,
      Segment.cuspidalContent_of_length_one _ rfl, ih]
    exact Multiset.singleton_add _ _

theorem columnLabel_singleton (Δ : T.Segment.{max u l,u}) : columnLabel {Δ} = memberLabel Δ := by
  change Multiset.map T.singletonSegment (Multisegment.cuspidalContent {Δ}) = _
  rw [Multisegment.cuspidalContent_singleton, Segment.cuspidalContent,
    Multiset.map_coe, List.map_ofFn]
  let f := fun i : Fin Δ.length => T.singletonSegment (Δ.member i)
  symm
  refine Eq.trans ?_ (Multiset.coe_eq_coe.mpr (Fin.revPerm.ofFn_comp_perm f))
  apply congrArg (fun g : Fin Δ.length → T.Segment.{max u l,u} =>
    (List.ofFn g : Multiset T.Segment.{max u l,u}))
  funext i
  change (T.singletonSegment (Δ.base.twist (((Δ.length : ℝ) - 1) / 2))).twist
    (((Δ.length : ℝ) - 1) / 2 - (i : ℕ)) = T.singletonSegment (Δ.member i.rev)
  rw [show (i.rev : ℕ) = Δ.length - 1 - (i : ℕ) by rw [Fin.val_rev]; omega]
  simp only [singletonSegment, Segment.member, Segment.twist, CuspidalDatum.twist_twist]
  congr 2
  have hi := i.isLt
  rw [Nat.cast_sub (by omega : (i : ℕ) ≤ Δ.length - 1), Nat.cast_sub Δ.length_pos, Nat.cast_one]
  ring

end Columns

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- Flatten a special block by restricting its Deligne factor to the norm diagonal. -/
theorem ArtinBlock.exists_columns (X : ArtinBlock.{u,t} F E)
    (h₀ : IsSupercuspidalCorrespondence _ c₀) :
    ∃ ψ : LRep nonarchimedean (weilSubgroup F E) X.rank,
      (∀ w b, Matrix.trace (ψ.val (w,b)).val =
        Matrix.trace (X.rep.val (w,(artinNorm F E).diagonal w)).val) ∧
      artinLabel c₀ ψ = columnLabel (artinLabel c₀ X.rep) := by
  let s (i : Fin (X.m+1)) := ((((X.m+1 : ℕ) : ℝ) - 1) / 2 - (i : ℕ))
  let Z := fun i : Fin (X.m+1) => twistL (artinPower F E (s i)) (X.adjusted 0)
  let e : (Σ _ : Fin (X.m+1), Fin (X.resize 0).rank) ≃ Fin X.rank :=
    Fintype.equivOfCardEq (by simp [rank, resize, Nat.mul_comm])
  obtain ⟨ψ,hψ⟩ := directSumL Z e
  have ht (w : weilSubgroup F E) (b : SL₂) : Matrix.trace (ψ.val (w,b)).val =
      Matrix.trace ((X.adjusted 0).val (w,b)).val * artinStringTrace (X.m+1) w := by
    have hd : Matrix.trace (ψ.val (w,b)).val = ∑ i, Matrix.trace ((Z i).val (w,b)).val := by
      rw [hψ, ← Matrix.trace_blockDiagonal']
      exact Equiv.sum_comp e.symm (fun z => (Matrix.blockDiagonal' fun i =>
        ((Z i).val (w,b)).val) z z)
    rw [hd, mul_comm, artinStringTrace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => trace_twistL_artinPower (X.adjusted 0) (s i) w b
  refine ⟨ψ,?_,?_⟩
  · intro w b
    rw [ht,X.adjusted_trace,symChar_zero,mul_one,X.character,symChar_diagonal]
  · rw [X.label]
    erw [columnLabel_singleton (X.seg c₀)]
    have hφ : artinLabel c₀ (X.adjusted 0) =
        {(fieldData F E).singletonSegment ((X.seg c₀).base.twist ((((X.m+1 : ℕ) : ℝ)-1)/2))} := by
      rw [X.adjusted_label c₀ h₀]
      simp only [Nat.cast_zero,zero_div,sub_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      rfl
    exact artinLabel_string c₀ h₀ (X.adjusted 0) (X.resize 0).pos ψ (X.m+1) ht hφ

theorem rowLabel_swap_tempered (h₀ : IsSupercuspidalCorrespondence _ c₀)
    (A : ARep nonarchimedean (weilSubgroup F E) n) (hn : 0 < n) (hA : TemperedA A) :
    rowLabel c₀ (swapRep A) = columnLabel (rowLabel c₀ A) := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} (associatedArtinRep A) hn
  choose ψ hψ hl using fun i => (B.X i).exists_columns c₀ h₀
  have ht (w : weilSubgroup F E) (b : SL₂) :
      Matrix.trace ((associatedArtinRep (swapRep A)).val (w,b)).val =
        ∑ i, Matrix.trace ((ψ i).val (w,b)).val := by
    change Matrix.trace (A.val ((w,(artinNorm F E).diagonal w),b)).val = _
    rw [tempered_eval hA,B.trace]
    exact Finset.sum_congr rfl fun i _ => (hψ i w b).symm
  rw [rowLabel, artinLabel_sum c₀ _ ψ (fun i => (B.X i).pos) ht, rowLabel,
    artinLabel_sum c₀ _ (fun i => (B.X i).rep) (fun i => (B.X i).pos) B.trace, map_sum]
  exact Finset.sum_congr rfl fun i _ => hl i

/-- The ordinary Langlands heads for both rows use one multisegment and its columns. -/
theorem RowContext.tempered_heads (r : RowContext.{u,t,l} F E)
    {k : ℕ} {d : Fin k → ℕ} {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    (ht : ∀ i, TemperedA (Y i)) (hd : ∀ i, 0 < d i)
    (src : r.Row Y) (tgt : r.Row (fun i => swapRep (Y i))) :
    ∃ M : (fieldData F E).Multisegment.{max u l,u},
      (∀ Δ ∈ M, HasCenter Δ 0) ∧ M.IsLanglandsHead src.rep ∧
      (columnLabel M).IsLanglandsHead tgt.rep := by
  obtain ⟨c,h₀,hc⟩ := assemblyOfFull r.full
  refine ⟨∑ i, rowLabel c (Y i), ?_, HasParameter.rowLabelHead c src.parameter hc hd, ?_⟩
  · refine Finset.sum_induction _ (fun M => ∀ Δ ∈ M, HasCenter Δ 0) ?_ ?_ ?_
    · intro A B hA hB Δ hΔ
      exact (Multiset.mem_add.mp hΔ).elim (hA Δ) (hB Δ)
    · simp
    · exact fun i _ => rowLabel_center c h₀ (Y i) (hd i) (ht i)
  · have hh := HasParameter.rowLabelHead c tgt.parameter hc hd
    rw [map_sum]
    have h (i : Fin k) := rowLabel_swap_tempered c h₀ (Y i) (hd i) (ht i)
    simpa only [h] using hh

end Langlands.Endoscopy.CoTempered.MixedOperators
