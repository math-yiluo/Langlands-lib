import Langlands.Endoscopy.Weighted.InducedConvolution
import Langlands.Endoscopy.Weighted.InducedFaceIso

/-! # Products of removed blocks in the induced families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Classical

universe u x y a b c v w
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {R : Node S} {h : InvariantCut σ M} {Place : Type*}

namespace InducedBlocks
variable (B C : InducedBlocks.{u,x,y} ρ R e)

/-- Read the removed block in a specified presentation of the same datum. -/
def removeAt {F : InducedDatum ρ R} (hd : F = C.datum)
    (d : LeviDirections F.η F.T) (i : InvariantFrame F.η (F.frame e)) :
    LeviBlock.{w,x,y} (d.cut.fixedRow d i ⊤) := by
  subst F
  exact C.remove

theorem removeAt_value {F : InducedDatum ρ R} (hd : F = C.datum)
    (d : LeviDirections F.η F.T) (i : InvariantFrame F.η (F.frame e))
    {f : Node S → ℂ} (hc : ∀ A, C.remove.value A = f (C.datum.nodeAt A))
    (A : d.cut.Interval) :
    (C.removeAt hd d i).value A = f (F.nodeAt A) := by
  subst F
  exact hc A

/-- Preserve the first retained block and form the measured product on the
removed side. The equality of data makes the two height spaces identical. -/
def removeProduct (hd : B.datum = C.datum) : InducedBlocks.{u,x,y} ρ R e where
  datum := B.datum
  directions := B.directions
  invariant := B.invariant
  keep := B.keep
  remove := B.remove.product (C.removeAt hd B.directions B.invariant)
    (B.directions.cut.hasRows B.directions B.invariant)

theorem removeProduct_value (hd : B.datum = C.datum) (he : InvariantFrame σ e)
    {L : h.Interval} (hr : (h.cuts E).Admits L R) {f g : Node S → ℂ}
    (hb : ∀ A, B.remove.value A = f (B.datum.nodeAt A))
    (hc : ∀ A, C.remove.value A = g (C.datum.nodeAt A)) (A : B.directions.cut.Interval) :
    (B.removeProduct C hd).remove.value A = h.convolution E e f g (B.datum.nodeAt A) :=
  B.datum.product_nodeAt h E he hr B.remove (C.removeAt hd B.directions B.invariant)
    hb (C.removeAt_value hd B.directions B.invariant hc) A

end InducedBlocks

namespace InducedBlockFamily
variable (I J : InducedBlockFamily.{u,x,y} h E e)

/-- One table gives the ordinary removed integrals on all induced faces. -/
def RemovedValues (f : Node S → ℂ) : Prop :=
  ∀ L R (hr : (h.cuts E).Admits L R),
    let B := I.row L R hr
    ∀ A : B.directions.cut.Interval, B.remove.value A = f (B.datum.nodeAt A)

variable {I J} {he : InvariantFrame σ e} {f g : Node S → ℂ}

theorem RemovedValues.compatible (hf : I.RemovedValues f) (he : InvariantFrame σ e) :
    I.RemovedCompatible he := by
  intro L R hr B A _
  rw [hf _ _ _ ⊤, InducedDatum.nodeAt_top, hf L R hr A]

theorem RemovedValues.at_node (hf : I.RemovedValues f) (he : InvariantFrame σ e)
    (P : PlacePartition Place) {L : h.Interval} (hr : (h.cuts E).Admits L R) :
    I.values P P.remove R = f R := by
  rw [I.values_at he P hr, InducedBlocks.value_remove, hf L R hr ⊤, InducedDatum.nodeAt_top]

theorem RemovedCompatible.values (hi : I.RemovedCompatible he) (P : PlacePartition Place) :
    I.RemovedValues (I.values P P.remove) := by
  intro L R hr B A
  by_cases ha : A = ⊤
  · subst A
    rw [InducedDatum.nodeAt_top, I.values_at he P hr, InducedBlocks.value_remove]
  · rw [I.values_at he P (B.datum.nodeAt_admits h E he hr A), InducedBlocks.value_remove]
    exact (hi L R hr A ha).symm

variable (I J)

/-- A common choice of induced datum on each admitted row. -/
def SameData : Prop := ∀ L R hr, (I.row L R hr).datum = (J.row L R hr).datum

def removeProduct (hd : I.SameData J) : InducedBlockFamily.{u,x,y} h E e where
  row L R hr := (I.row L R hr).removeProduct (J.row L R hr) (hd L R hr)

variable {I J}

theorem RemovedValues.product (hi : I.RemovedValues f) (hj : J.RemovedValues g)
    (he : InvariantFrame σ e) (hd : I.SameData J) :
    (I.removeProduct J hd).RemovedValues (h.convolution E e f g) := by
  intro L R hr _ A
  exact (I.row L R hr).removeProduct_value (J.row L R hr) (hd L R hr) he hr
    (hi L R hr) (hj L R hr) A

theorem RemovedCompatible.product (hi : I.RemovedCompatible he) (hj : J.RemovedCompatible he)
    (hd : I.SameData J) : (I.removeProduct J hd).RemovedCompatible he := by
  let P : PlacePartition Bool := ⟨{true}, {false}, by simp, by simp, by simp⟩
  exact ((hi.values P).product (hj.values P) he hd).compatible he

theorem Compatible.removed (hi : I.Compatible he) : I.RemovedCompatible he :=
  fun L R hr A _ => (hi L R hr A).2

/-- Only the first factor needs compatibility on the retained side. -/
theorem Compatible.removeProduct (hi : I.Compatible he) (hj : J.RemovedCompatible he)
    (hd : I.SameData J) : (I.removeProduct J hd).Compatible he := by
  let P : PlacePartition Bool := ⟨{true}, {false}, by simp, by simp, by simp⟩
  have hf := (hi.removed.values P).product (hj.values P) he hd
  intro L R hr B A
  refine ⟨(hi L R hr A).1, ?_⟩
  rw [hf _ _ _ ⊤, InducedDatum.nodeAt_top, hf L R hr A]

theorem values_removeProduct (hd : I.SameData J) (hi : I.RemovedCompatible he)
    (hj : J.RemovedCompatible he) (P : PlacePartition Place) :
    (I.removeProduct J hd).values P P.remove =
      h.convolution E e (I.values P P.remove) (J.values P P.remove) := by
  funext R
  by_cases ha : ∃ L, (h.cuts E).Admits L R
  · exact ((hi.values P).product (hj.values P) he hd).at_node he P ha.choose_spec
  · simp only [values, InvariantCut.convolution, dite_eq_right ha]

theorem removeProduct_ordinary (hd : I.SameData J) (hi : I.RemovedCompatible he)
    (hj : J.RemovedCompatible he) (H : (h.cuts E).Centers (h.spaces e))
    (P : PlacePartition Place) {Index : Type*} (Q : PlacePartition Index) :
    H.rows.Ordinary Q (Q.assemble (I.values P P.remove) (J.values P P.remove)
      ((I.removeProduct J hd).values P P.remove)) := by
  rw [values_removeProduct hd hi hj]
  exact h.convolution_ordinary he H Q _ _

end InducedBlockFamily
end Langlands.Endoscopy.Weighted
