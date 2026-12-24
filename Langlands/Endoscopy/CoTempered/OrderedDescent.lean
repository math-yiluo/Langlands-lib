import Langlands.Endoscopy.CoTempered.OrderedImages
import Langlands.Endoscopy.CoTempered.SwapRealization

/-! # A common terminal comparison for induction and the reflection -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open MeasureTheory ComponentEuler

universe u v w i g r o j a l z

namespace OrderedDescent
section
variable {L : LocalGroup.{g}} {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ L.X V} {σ : Representation ℂ L.X W}

/-- The connected model for a reflection with a natural terminal
identification and the discrepancy at the outside representative. -/
def Reflection (D : IndexTwo L.identity.toSubgroup) (χ : L.X →* ℂˣ)
    (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
    (A : ρ.IntertwiningMap ρ) (T : σ.IntertwiningMap σ) (s : IsSmooth σ) : Prop :=
  ∃ (N : AubertModel.{g,r,z} ρ A σ T) (E : N.TerminalComparison s F),
    N.Q.IsStableUnderRetracts ∧ N.restrict.range = L.identity.toSubgroup ∧
    (∀ x : F.obj (SmoothRep.of σ s), E.comparison ((F.obj (SmoothRep.of σ s)).representation D.ε x) =
      (χ D.ε : ℂ) • ρ D.ε (E.comparison x)) ∧
    (Nonempty N.Ordinary ∨ Nonempty N.Componentwise)

end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max j g r,o} K} {T : B.Transfers.{u,v,w,i,g,max j g r,o,a}}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

set_option maxHeartbeats 2800000 in
/-- For one block the outside equation replaces the equivalence of the
two entire inductions. Use the same degree, complex and correction. -/
def Comparisons (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    (D : IndexTwo (B.group x).identity.toSubgroup)
    (M : (B.group x).AubertModels.{g,max j g r}) (ι : Type j) : Prop :=
  let L := B.group x
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∃ (_ : LocallyCompactSpace L.identity.toSubgroup) (_ : NonarchimedeanGroup L.identity.toSubgroup)
    (_ : Fintype ι) (_ : LinearOrder ι) (C : D.TerminalData ι)
    (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) (_ : μ.IsHaarMeasure),
    (∀ b : X.swap.old.Occ, ∃ m : ℕ, LabelTerms.{g,max j r,j} C M (X.swap.old.label b) m Z μ) ∧
    ∀ d : (B.packet q.residual).Occ,
      let b := (B.packet q.residual).toSupport d
      let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
      ∃ (s : IsSmooth (R.ind q b)) (n : ℕ),
        let A := SmoothRep.pullback e (SmoothRep.of (R.ind q b) s)
        ExactTerminal.{g,max j r,j} C A n ∧
        (p.t ≠ 1 → Nonempty ((C.fullObj.{j,g,max j r} n A).representation.Equiv
          (twist (Z.correction D) (R.ind p c)))) ∧
        (p.t = 1 → Reflection.{g,max j g r,z} (L := L) D (Z.correction D)
          (C.fullFunctor.{j,g,max j r} n) (R.selfMap p p.flipAll c)
          (pullOperator e (R.selfMap q q.flipAll b)) A.isSmooth)

end OrderedDescent

set_option maxHeartbeats 3200000 in
/-- Correct the terminal functor itself before descending the operators.
The outside equation requires no support alternative for the correction. -/
def OrderedDescentStatement : Prop :=
  (∀ {L : LocalGroup.{g}} {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ L.X V} {σ : Representation ℂ L.X W}
    (D : IndexTwo L.identity.toSubgroup) (χ : L.X →* ℂˣ), L.identity.toSubgroup ≤ χ.ker →
    ∀ (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
      (A : ρ.IntertwiningMap ρ) (T : σ.IntertwiningMap σ) (s : IsSmooth σ),
      OrderedDescent.Reflection.{g,r,z} (L := L) D χ F A T s →
      Nonempty ((F.obj (SmoothRep.of σ s)).representation.Equiv (twist χ ρ)) ∧
        ∃ N : AubertModel.{g,r,z} ρ A σ T,
          N.Descent ∧ (Nonempty N.Ordinary ∨ Nonempty N.Componentwise)) ∧
  (OrderedImagesStatement.{u,v,w,i,g,r,o,j,a,l} →
    ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
      {B : PacketTable.{u,v,w,i,g,max j g r,o} K} {T : B.Transfers.{u,v,w,i,g,max j g r,o,a}}
      {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
      (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
      (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
      (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
      (D : IndexTwo (B.group x).identity.toSubgroup) (M : (B.group x).AubertModels.{g,max j g r}),
      M.dual = J.dual (B.P x).group → R.Compatible X.swap.original →
      (∀ b, (B.packet p.residual).label (e₀ b) = (Y.packet J).label b) →
      (∃ ι : Type j, OrderedDescent.Comparisons.{u,v,w,i,g,r,o,j,a,l,z} X p Y q R h e₀ D M ι) →
      OrderedTerminal.Terms.{u,v,w,i,g,max j r,o,j} X.swap D M ∧
        MatchedInductions.{u,v,w,i,g,max j r,o,a,l,z} X J p Y q R h)

end Langlands.Endoscopy.CoTempered
