import Langlands.Endoscopy.Weighted.InducedCutRows
import Langlands.Endoscopy.Weighted.LocalLeviBlock

/-! # Splitting of measured products throughout the induced system -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Classical

universe u x y a b c v w
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {Place : Type*} {h : InvariantCut σ M}

/-- Two measured blocks on an induced system in common coordinates. -/
structure InducedBlocks (ρ : Γ →* D.datum.Aut) (R : Node S)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  datum : InducedDatum ρ R
  directions : LeviDirections datum.η datum.T
  invariant : InvariantFrame datum.η (datum.frame e)
  keep : LeviBlock.{w,u,u} (directions.cut.fixedRow directions invariant ⊤)
  remove : LeviBlock.{w,x,y} (directions.cut.fixedRow directions invariant ⊤)

namespace InducedBlocks
variable {R : Node S} (B : InducedBlocks.{u,x,y} ρ R e) (P : PlacePartition Place)

/-- The two individual integrals and their product integral at the top of the row. -/
def value (W : Set Place) : ℂ :=
  B.directions.cut.blockValues B.directions B.invariant P B.keep B.remove W ⊤

@[simp] theorem value_keep : B.value P P.keep = B.keep.value ⊤ := by
  simp only [value, InvariantCut.blockValues, PlacePartition.assemble_keep]

@[simp] theorem value_remove : B.value P P.remove = B.remove.value ⊤ := by
  simp only [value, InvariantCut.blockValues, PlacePartition.assemble_remove]

theorem split {L : h.Interval} (hr : (h.cuts E).Admits L R) (he : InvariantFrame σ e)
    (f g : Node S → ℂ) (hf : ∀ A, f (B.datum.nodeAt A) = B.keep.value A)
    (hg : ∀ A, g (B.datum.nodeAt A) = B.remove.value A) :
    B.value P P.whole = ∑ A, ∑ A', ((h.spaces e).d L A A' : ℂ) *
      ((h.cuts E).face A).value f R * ((h.cuts E).face A').value g R := by
  rw [← B.datum.splitting_sum h E he hr B.directions.cut f g]
  unfold value
  rw [B.directions.cut.block_splits B.directions B.invariant P B.keep B.remove ⊤]
  simp only [InvariantCut.blockValues, PlacePartition.assemble_keep,
    PlacePartition.assemble_remove, hf, hg]

end InducedBlocks

/-- Integral blocks at each admitted subsystem in each original Levi. -/
structure InducedBlockFamily (h : InvariantCut σ M) (E : RootInduction ρ σ S M)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  row : ∀ L R, (h.cuts E).Admits L R → InducedBlocks.{u,x,y} ρ R e

namespace InducedBlockFamily
variable (I : InducedBlockFamily.{u,x,y} h E e) (he : InvariantFrame σ e)
  (P : PlacePartition Place)

/-- Ordinary node integrals, extended by zero where there is no admitting Levi. -/
def values (W : Set Place) (R : Node S) : ℂ :=
  if hr : ∃ L, (h.cuts E).Admits L R then (I.row hr.choose R hr.choose_spec).value P W else 0

include he in
theorem values_at {L : h.Interval} {R : Node S} (hr : (h.cuts E).Admits L R) (W : Set Place) :
    I.values P W R = (I.row L R hr).value P W := by
  have hex : ∃ L, (h.cuts E).Admits L R := ⟨L, hr⟩
  rw [values, dite_eq_left hex]
  have hl := h.admits_unique he hex.choose_spec hr
  subst L
  rfl

/-- Restricting either block to an induced Levi gives the corresponding
integral of the smaller subsystem. No product comparison is required. -/
def Compatible (he : InvariantFrame σ e) : Prop :=
  ∀ L R (hr : (h.cuts E).Admits L R),
    let B := I.row L R hr
    ∀ A : B.directions.cut.Interval,
      let C := I.row (B.datum.liftCut h A) (B.datum.nodeAt A) (B.datum.nodeAt_admits h E he hr A)
      C.keep.value ⊤ = B.keep.value A ∧ C.remove.value ⊤ = B.remove.value A

/-- The ordinary splitting required for the stable recursion, at every admitted node. -/
theorem ordinary (H : (h.cuts E).Centers (h.spaces e)) (hc : I.Compatible he) :
    H.rows.Ordinary P (I.values P) := by
  intro L R hr
  change (h.cuts E).Admits L R at hr
  rw [I.values_at he P hr]
  refine (I.row L R hr).split P hr he _ _ ?_ ?_
  · intro A
    rw [I.values_at he P ((I.row L R hr).datum.nodeAt_admits h E he hr A),
      InducedBlocks.value_keep]
    exact (hc L R hr A).1
  · intro A
    rw [I.values_at he P ((I.row L R hr).datum.nodeAt_admits h E he hr A),
      InducedBlocks.value_remove]
    exact (hc L R hr A).2

end InducedBlockFamily
end Langlands.Endoscopy.Weighted
