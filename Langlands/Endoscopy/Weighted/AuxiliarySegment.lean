import Langlands.Endoscopy.Weighted.SegmentFaces
import Langlands.Endoscopy.Weighted.CorootPoint

/-! # Standard auxiliary comparison from the measured transverse segments -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Classical GMFamily
open scoped ValuativeRel
universe u x y a b c v w
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

namespace InducedDatum
variable {R : Node S} (F : InducedDatum ρ R) {k : InvariantCut F.η F.T}
  {T : LeviRootRow (k.fixedSpaces (F.frame e)) ⊤} (B : LeviBlock.{w,x,y} T)

/-- A full chamber calculation on an induced system. Use the common
Euclidean coordinates for the direction whenever the root is present. -/
def SegmentBlock (i : D.I) (v : V) (m z : ℂ) : Prop :=
  (i ∈ R.val → ∃ x : InvariantCut.ambient (F.frame e) F.η, x.val = v ∧ B.Segment x m z) ∧
  (i ∉ R.val → B.ConstantOfMass m)

theorem value_of_segmentBlock (h : InvariantCut σ M) (he : InvariantFrame σ e)
    (E : RootInduction ρ σ S M) {i : D.I} {m z : ℂ}
    (hs : F.SegmentBlock B i (h.corootPoint e i).val m z) (N : k.Interval) :
    B.value N = (k.fixedSpaces (F.frame e)).transverseValue N (i ∈ (F.nodeAt N).val) m z := by
  by_cases hi : i ∈ R.val
  · obtain ⟨j, hj⟩ := F.index.surjective ⟨i, hi⟩
    have hij : (F.index j).val = i := congrArg Subtype.val hj
    have hm : j ∈ N.roots ↔ i ∈ (F.nodeAt N).val := by
      refine ⟨fun hh => ⟨j, hh, hij⟩, ?_⟩
      rintro ⟨l, hl, heq⟩
      have : l = j := F.index.injective (Subtype.ext (heq.trans hij.symm))
      exact this ▸ hl
    obtain ⟨x, hx, hb⟩ := hs.1 hi
    have heq : x = k.corootPoint (F.frame e) j := by
      apply Subtype.ext
      rw [hx, F.corootPoint_val h k he E, hij]
    rw [B.value_of_segment hb, heq, k.corootPoint_mem_iff (F.invariant (he.twist E)), hm]
  · have hn : i ∉ (F.nodeAt N).val := by
      rintro ⟨j, _, rfl⟩
      exact hi (F.index j).property
    simp only [B.value_of_constant (hs.2 hi).1, (hs.2 hi).2, LeviSpaces.transverseValue,
      hn, and_false, ite_false]

end InducedDatum

namespace RootInduction.LocalData.Auxiliary
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {A : InducedDiagram E} {L : E.LocalData A π e} {p : ℕ} [Fact p.Prime] [CharP F p]
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}
  (X : L.Auxiliary.{u,x,y} hw hg hc he)

/-- The original and induced heights, tested only on full chambers in
each system. The first moment `z` includes the projected coroot length. -/
structure Segment (i : D.I) (m z : ℂ) : Prop where
  outside : i ∉ M
  nonzero : m ≠ 0
  original : X.remove.Segment (L.C.invariantCut.corootPoint e i) m z
  induced : ∀ j, (A j).SegmentBlock (X.induced j) i (L.C.invariantCut.corootPoint e i).val m z
  lower : ∀ N hn R hr,
    (L.lowerModel hw hg hc N R hr).datum.SegmentBlock (X.lower N hn R hr) i
      (L.C.invariantCut.corootPoint e i).val m z

/-- Full segment data gives the comparison on every row and the
nonvanishing needed to cancel the auxiliary factor. -/
def comparisonOfSegment {i : D.I} {m z : ℂ} (s : X.Segment i m z) : X.Comparison :=
  X.comparisonOfTransverse i s.outside m z s.nonzero
    (fun N => by rw [X.remove.value_of_segment s.original,
      L.C.invariantCut.corootPoint_mem_iff he])
    (fun j => (A j).value_of_segmentBlock _ L.C.invariantCut he E (s.induced j))
    (fun N hn R hr => (L.lowerModel hw hg hc N R hr).datum.value_of_segmentBlock _
      L.C.invariantCut he E (s.lower N hn R hr))

end RootInduction.LocalData.Auxiliary
end Langlands.Endoscopy.Weighted
