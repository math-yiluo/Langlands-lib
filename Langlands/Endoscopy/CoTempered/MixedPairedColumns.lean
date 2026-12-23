import Langlands.Endoscopy.CoTempered.MixedTemperedColumns
import Langlands.Endoscopy.CoTempered.MixedPairedOrder
import Langlands.Endoscopy.CoTempered.MixedColumnTwist
import Langlands.Endoscopy.TwistedAubert.ColumnWeylStatement

/-! # Paired columns of the normalized target module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Whittaker
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Classification Langlands.Classification.SegmentCenter
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PadicField.TopologicalData TwistedAubert DualPairs
universe u t l v
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {α : Type v} {n : ℕ}

/-- Identification of the cuspidal content with a multiset of labels carrying
an involution. Only labels in the multiset need to be distinguished and matched. -/
structure PairedColumns (r : RowContext.{u,t,l} F E) (D : α → α) (P : Multiset α)
    (M : (fieldData F E).Multisegment.{max u l,u}) where
  involutive : Function.Involutive D
  stable : P.map D = P
  ρ : α → (fieldData F E).CuspidalDatum.{max u l,u}
  content : P.map ρ = M.cuspidalContent
  faithful : ∀ a ∈ P, ∀ b ∈ P, ρ a = ρ b → a = b
  matched : ∀ a ∈ P, r.Matched (ρ a) (ρ (D a))

namespace PairedColumns
variable {r : RowContext.{u,t,l} F E} {D : α → α} {P : Multiset α}
    {M : (fieldData F E).Multisegment.{max u l,u}} (A : PairedColumns r D P M)

private abbrev weight (a : α) := Real.log (A.ρ a).scalarUniformizerNorm

private def order : PairedOrder D P A.weight :=
  (PairedOrder.exists_order A.involutive A.stable
    (w := A.weight) fun a h => (A.matched a h).log_norm).some

private theorem mem (i : Fin A.order.entries.length) : A.order.entries.get i ∈ P := by
  have h : A.order.entries.get i ∈ (A.order.entries : Multiset α) :=
    Multiset.mem_coe.mpr (List.get_mem _ _)
  rw [A.order.content] at h
  exact h

private abbrev col (i : Fin A.order.entries.length) := A.ρ (A.order.entries.get i)

private theorem col_content : (List.ofFn A.col : Multiset _) = M.cuspidalContent := by
  change (List.ofFn (A.ρ ∘ A.order.entries.get) :
    Multiset (fieldData F E).CuspidalDatum.{max u l,u}) = _
  rw [← List.map_ofFn,List.ofFn_get,← Multiset.map_coe,A.order.content,A.content]

private theorem ordered : (fieldData F E).IsPrecedenceOrdered
    (fun i => (fieldData F E).singletonSegment (A.col i)) := by
  intro i j hij hp
  have hs : A.weight (A.order.entries.get i) ≤ A.weight (A.order.entries.get j) :=
    List.pairwise_iff_get.mp A.order.sorted i j hij
  obtain ⟨k,hk,he⟩ := hp.2
  change A.col j = (A.col i).twist k at he
  have ht : (A.col j).scalarUniformizerNorm < (A.col i).scalarUniformizerNorm := by
    rw [he]
    simpa only [CuspidalDatum.twist_zero] using
      (A.col i).strictAnti_scalarUniformizerNorm_twist (show (0 : ℝ) < k by exact_mod_cast hk)
  exact (not_lt_of_ge hs) (Real.strictMonoOn_log (A.col j).scalarUniformizerNorm_pos
    (A.col i).scalarUniformizerNorm_pos ht)

private theorem col_sum (C : ColumnOrder M n) : ∑ i, (A.col i).rank = n := by
  have h := congrArg (fun s : Multiset (fieldData F E).CuspidalDatum.{max u l,u} =>
    (s.map CuspidalDatum.rank).sum) (A.col_content.trans C.content.symm)
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,Function.comp_apply] at h
  exact h.trans C.sum

private def columns (C : ColumnOrder M n) : ColumnOrder M n :=
  ⟨_,A.col,A.col_sum C,A.col_content,A.ordered⟩

private theorem pair_rank (i : Fin A.order.left.length) (b : Bool) :
    (A.col (A.order.index (.inl (i,b)))).rank = (A.ρ (A.order.left.get i)).rank := by
  have h := A.mem (A.order.index (.inl (i,false)))
  rw [A.order.first] at h
  cases b
  · rw [col,A.order.first]
  · rw [col,A.order.last]
    exact (A.matched _ h).choose

private def sizes (C : ColumnOrder M n) : PairSizes n A.order.left.length where
  dim i := (A.ρ (A.order.left.get i)).rank
  pos i := (A.ρ (A.order.left.get i)).rank_pos
  fits := by
    have h := A.col_sum C
    rw [← Equiv.sum_comp A.order.index,Fintype.sum_sum_type,Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool,A.pair_rank,Finset.sum_add_distrib] at h
    rw [two_mul]
    exact le_trans (Nat.le_add_right _ _) h.le

private theorem distinct : Function.Injective (fun a => A.col (A.order.index (.inr a))) := by
  intro i j he
  have h := A.faithful _ (A.mem _) _ (A.mem _) he
  rw [A.order.center,A.order.center] at h
  have hd : A.order.middle.Nodup := Multiset.coe_nodup.mp A.order.labeling.2.1
  exact List.nodup_iff_injective_get.mp hd h

private theorem match_col (i : Fin A.order.entries.length) :
    r.Matched (A.col i) (A.col (A.order.mate i)) := by
  simp only [col,A.order.mate_get A.involutive]
  exact A.matched _ (A.mem i)

variable {k : ℕ} {d : Fin k → ℕ}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    (src : r.Row Y) (tgt : r.Row (fun i => swapRep (Y i)))
    (hy : (columnLabel M).IsLanglandsHead tgt.rep)

private def orbits (C : ColumnOrder M (∑ i, d i)) :
    ColumnOrbits ((A.columns C).columns tgt hy).shape A.order.mate (A.sizes C) where
  t := A.order.middle.length
  index := A.order.index
  pair := A.order.mate_pair
  fixed := A.order.mate_fixed
  size := A.pair_rank

include A hy in
/-- The orbit count used by the Weyl comparison is the pair count of the labels. -/
theorem terminal (weyl : ColumnWeylStatement.{u,l,u})
    (hc : ∀ Δ ∈ M, HasCenter Δ 0) (hx : M.IsLanglandsHead src.rep)
    (hs : MixedCross.sign r.lift Y = (-1 : ℂ)^pairCount D P) :
    TerminalSign (src.complex r.continuous) tgt.rep tgt.action (MixedCross.sign r.lift Y) := by
  let := (fieldData F E).topology
  obtain ⟨C⟩ := ColumnOrder.of_head hy
  have hfix : ((A.columns C).complex tgt hy).FixesFunctional
      (upperUnipotent _ E.field) (entrywiseCharacter r.ψ.complex _) :=
    ⟨tgt.normalized.functional,tgt.normalized.op.nonzero,tgt.normalized.op.normalized⟩
  obtain ⟨geo⟩ := weyl (E := E.asPadicField (p := p)) r.σ r.square tgt.pos
    ((A.columns C).complex tgt hy) ((A.columns C).columns tgt hy) (A.sizes C)
    A.order.mate (A.orbits tgt hy C) r.ψ r.continuous r.invariant rfl hfix
    A.order.opposite A.distinct A.match_col
  rw [A.order.count A.involutive] at hs
  exact (A.columns C).terminal src tgt hy hc hx geo hs

end PairedColumns
end Langlands.Endoscopy.CoTempered.MixedOperators
