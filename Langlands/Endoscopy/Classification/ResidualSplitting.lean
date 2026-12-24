import Langlands.Endoscopy.Classification.ResidualTwists
import Langlands.Endoscopy.Classification.FiniteConstituents

/-! # The unmarked splitting from the induction character formula -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open ECR.Parabolic HarmonicAnalysis
open scoped Classical
universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}

namespace ProperInduction
variable (p : B.ProperInduction x) (T : B.GeneralLinear)
    (P : ParabolicModel (B.group x).X (p.Levi T))
    {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}
    (J : Induction A B.S (B.P p.residual) (B.P x) I)

/-- The analytic induction formula on the residual packet support, with
the same constant term as the formal induction matrix. -/
structure InductionTrace : Prop where
  admissible : ∀ c : p.Class, IsAdmissible (p.ind T P c)
  finite : ∀ c : p.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X)
    (p.ind T P c).asModule
  trace : ∀ (c : p.Class) (f : B.S.Test (B.P x).group),
    Character.distribution (B.group x).haar (p.ind T P c) (admissible c) f =
      ∑ j, A.theta ((J.ct f).gl j) *
        B.S.theta (B.P p.residual).group c.val ((J.ct f).rest j)

variable {p T P J}

theorem InductionTrace.classes (h : p.InductionTrace T P J)
    (c : p.Class) (D : LocalGroup.ConstituentList.{g,max g r} (B.group x))
    (hd : D.Splits (p.ind T P c)) : I c.val = D.classes := by
  apply B.S.realize_injective (localIndependence.2 B x)
  funext f
  rw [J.trace, ← h.trace c f, hd.character (h.admissible c)]
  simp only [LocalGroup.ConstituentList.classes, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((B.S.realize_single (G := (B.P x).group) (D.label j) 1 f).trans
    (one_mul _)).symm

/-- The formal matrix agrees with the list of actual irreducible summands
at each supported class. No multiplicity restriction is needed. -/
theorem InductionTrace.unmarked (h : p.InductionTrace T P J)
    (hs : ∀ c : p.Class, Representation.IsSemisimpleRepresentation (p.ind T P c)) :
    Nonempty (p.Unmarked T P I) := by
  choose D hd using fun c : p.Class => (B.group x).constituents_of_semisimple
    (p.ind T P c) (h.admissible c) (h.finite c) (hs c)
  let empty : LocalGroup.ConstituentList.{g,max g r} (B.group x) := ⟨0,Fin.elim0⟩
  let U := Function.extend (fun c : p.Class => c.val) D (fun _ => empty)
  have hu (c : p.Class) : U c.val = D c :=
    Subtype.val_injective.extend_apply D (fun _ => empty) c
  have hU (c : p.Class) : (U c.val).Splits (p.ind T P c) := by rw [hu]; exact hd c
  refine ⟨{
    summand := fun a => ULift.{o} (Fin (U a).length)
    label := fun a j => (U a).label j.down
    splitting := fun c => (hU c).lift.some
    matrix := ?_ }⟩
  intro c
  rw [h.classes c _ (hU c)]
  exact (Equiv.sum_comp (Equiv.ulift : ULift.{o} (Fin (U c.val).length) ≃ _)
    (fun j => Finsupp.single ((U c.val).label j) (1 : ℂ))).symm

theorem InductionTrace.unmarked_of_unitary (h : p.InductionTrace T P J)
    (hu : ∀ c : p.Class, IsUnitarizable (p.ind T P c)) :
    Nonempty (p.Unmarked T P I) :=
  h.unmarked fun c => admissibleUnitarySemisimplicity (B.group x).X
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal _)
    _ _ (h.admissible c) (hu c)

end ProperInduction

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)

/-- A residual criterion based on induction of individual representations.
The semisimplicity condition concerns only the smaller packet inductions. -/
def ResidualTraceInput (x : Key K) : Prop :=
  ∀ (p : B.ProperInduction x), p.t = 1 →
    ¬ (∀ j, B.C.dualConj (p.gl j) = p.gl j) →
    B.HasDetAction p.residual ∧ B.HasDetAction x ∧
    ∃ (P : ParabolicModel (B.group x).X (p.Levi R.linear))
      (A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks) (I : p.MatrixOfClasses)
      (J : Induction A B.S (B.P p.residual) (B.P x) I),
      P.Normalized (B.group x) ∧ p.InductionTrace R.linear P J ∧
      (∀ c : p.Class, Representation.IsSemisimpleRepresentation (p.ind R.linear P c)) ∧
        p.TransferTests D J

theorem residualTransfer_of_trace (h : R.ResidualTraceInput.{u,v,w,i,g,r,o,a,l} x) :
    R.ResidualTransfer.{u,v,w,i,g,max g r,o,a,l} x := by
  intro p ht hn
  obtain ⟨hs,ha,P,A,I,J,hP,hJ,hss,htest⟩ := h p ht hn
  exact ⟨hs,ha,P,A,I,J,hP,hJ.unmarked hss,htest⟩

theorem residualInput_of_trace (removal : B.PairRemoval x)
    (normalized : ∀ (p : B.Presentation x), p.t = 1 → (R.model p).Normalized (B.group x))
    (h : R.ResidualTraceInput.{u,v,w,i,g,r,o,a,l} x) :
    R.ResidualInput.{u,v,w,i,g,max g r,o,a,l} x :=
  R.residualInput_of_transfer removal normalized (R.residualTransfer_of_trace h)

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
