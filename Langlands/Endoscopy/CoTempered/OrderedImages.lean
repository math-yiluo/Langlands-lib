import Langlands.Endoscopy.CoTempered.OrderedTerminal
import Langlands.Endoscopy.CoTempered.TerminalAction
import Langlands.Endoscopy.CoTempered.ComponentTerminalRetract

/-! # Applying a signed complex to a matched induction -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open MeasureTheory ComponentEuler

universe u v w i g r o j a l

namespace OrderedImages
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max j g r,o} K} {T : B.Transfers.{u,v,w,i,g,max j g r,o,a}}

/-- The canonical change of coordinates between equal catalog indices. -/
def along {B : PacketTable.{u,v,w,i,g,r,o} K} {H H' : B.C.G} (e : H' = H) : (B.Y.group H).X ≃ₜ* (B.Y.group H').X := by
  subst H'
  exact ContinuousMulEquiv.refl _

variable {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

set_option maxHeartbeats 2200000 in
/-- The signed Euler computations on the original row and a comparison on
each entire induction. The degrees are independent choices. -/
def Comparisons (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    (D : IndexTwo (B.group x).identity.toSubgroup)
    (M : (B.group x).AubertModels.{g,max j g r}) (ι : Type j) : Prop :=
  let L := B.group x
  let e := along (B := B) (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∃ (_ : LocallyCompactSpace L.identity.toSubgroup) (_ : NonarchimedeanGroup L.identity.toSubgroup)
    (_ : Fintype ι) (_ : LinearOrder ι) (C : D.TerminalData ι)
    (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) (_ : μ.IsHaarMeasure),
    (∀ b : X.swap.old.Occ, ∃ m : ℕ, LabelTerms.{g,max j r,j} C M (X.swap.old.label b) m Z μ) ∧
    ∀ d : (B.packet q.residual).Occ,
      let σ := R.ind q ((B.packet q.residual).toSupport d)
      let ρ := R.ind p ((B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d)))
      ∃ (s : IsSmooth σ) (n : ℕ),
        let A := SmoothRep.pullback e (SmoothRep.of σ s)
        ExactTerminal.{g,max j r,j} C A n ∧
        Nonempty ((C.fullObj.{j,g,max j r} n A).representation.Equiv (twist (Z.correction D) ρ))

end OrderedImages

set_option maxHeartbeats 2200000 in
/-- Concentration on a label determines the degree of every exact terminal
complex with those terms. In a matched induction, one splitting suffices to
identify the corrected terminal images of all irreducible subrepresentations. -/
def OrderedImagesStatement : Prop :=
  (∀ {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type j} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max j g r}) (Z : CenterRanks) (μ : Measure L.identity.toSubgroup)
    [μ.IsHaarMeasure] (π : L.Irr.{g,max j g r}) (m n : ℕ),
    LabelTerms.{g,max j r,j} C M π m Z μ → ExactTerminal.{g,max j r,j} C (L.model π) n → m = n) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max j g r,o} K} {T : B.Transfers.{u,v,w,i,g,max j g r,o,a}}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    (D : IndexTwo (B.group x).identity.toSubgroup) (M : (B.group x).AubertModels.{g,max j g r}),
      M.dual = J.dual (B.P x).group → R.Compatible X.swap.original →
      (∃ ι : Type j, OrderedImages.Comparisons.{u,v,w,i,g,r,o,j,a,l} X p Y q R h e₀ D M ι) →
      OrderedTerminal.Terms.{u,v,w,i,g,max j r,o,j} X.swap D M ∧
        TerminalAction.Induces.{u,v,w,i,g,max j r,o,a,l} X J p Y q R h e₀

end Langlands.Endoscopy.CoTempered
