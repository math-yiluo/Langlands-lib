import Langlands.Endoscopy.CoTempered.OrderedProduct

/-! # Haar and Weyl compatibility of the signed cycle coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers Tempered MeasureTheory
open scoped Classical
universe u v k i g r o a d

namespace OrderedProduct
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {x : Key K} {p : B.Presentation x}

/-- The change of sign between consecutive positions puts the remaining
flip at the last output, including on a cycle of length one. -/
structure Cycles (w : p.Weyl) (C : CycleCoordinates (Fin p.t)) : Prop where
  start : ∀ j, C.change j 0 = 0
  step : ∀ j k, w.perm.symm (C.pos ⟨j,k⟩) = C.pos ⟨j,finRotate (C.m j + 1) k⟩
  label : ∀ j k, p.gl (C.pos ⟨j,k⟩) = p.gl (C.pos ⟨j,0⟩)
  parity : ∀ j, C.sign j = ∑ k, w.flip (C.pos ⟨j,k⟩)
  transport : ∀ j k, w.flip (C.pos ⟨j,k⟩) + C.change j (finRotate (C.m j + 1) k) =
    C.change j k + if k = Fin.last (C.m j) then C.sign j else 0

end OrderedProduct

open OrderedProduct

set_option maxHeartbeats 1800000 in
/-- Choose the signed cycles and realize the resulting change of variables
by a multiplicative chart preserving the actual product Haar measures. -/
def OrderedConjugationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {x : Key K} {p : B.Presentation x} (w : p.Weyl),
    (∃ C, Cycles w C) ∧
    ∀ {D : B.Transfers.{u,v,k,i,g,max g r,o,a}} {R : D.Operators}
      (F : R.LeviFactors p) (U : R.linear.Twists p),
      R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
      ∀ T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w, Cycles w T.C →
        letI := F.countGL
        ∀ e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p, Reads (R := R) T e →
          (∀ y z, e (y * z) = e y * e z) ∧
          MeasurePreserving e (Measure.pi fun j => (T.X j).haar) (R.linear.glGroup p).haar ∧
          ∀ z h, (R.lift p w).act (e z, h) = (e (fun j => T.η j (z j)), h)

end Langlands.Endoscopy.CoTempered
