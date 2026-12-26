import Langlands.Endoscopy.CoTempered.OrderedPositions
import Langlands.Endoscopy.CoTempered.OrderedLifts
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Opposite positions for the paired residual occurrences -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open OrderedConnected OrderedPositions
universe t v k i g r o a l f b d s z

namespace OrderedPacketPositions
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}

/-- The tensor product used by the packet operators, as a finite length object. -/
abbrev coefficient (R : T.Operators) (p : B.Presentation x) (c : p.Class) :
    FinRep.{g,r} (R.linear.Levi p) :=
  ⟨SmoothRep.of _ (R.inducing_admissible p c).1,
    SmoothRep.hasFiniteLength_of_isIrreducible (R.inducing_simple p c)⟩

set_option maxHeartbeats 8000000 in
/-- Conditions on the actual inducing coefficients for two fixed classes. -/
def AtClasses {x' : Key K} (p : B.Presentation x)
    (q : B.Presentation x') (R : T.Operators)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] {E : RationalRealization F (B.group x).X}
    {e : (B.group x).X ≃ₜ* (B.group x').X}
    (D : Position E e (R.model q) (R.model p))
    (ho : RationalAubertOppositeInductionStatement.{g,r}) (y : q.Class) (c : p.Class) : Prop :=
  let U := coefficient R q y
  let V := coefficient R p c
  (D.P.realizeLevi D.m).IsAubertDual (pull D.k U).obj V.obj ∧
    (p.t = 1 → D.Analytic U V (w := R.lift q q.flipAll.toWeyl)
      (w' := R.lift p p.flipAll.toWeyl) (R.op q q.flipAll y) (R.op p p.flipAll c) ho)

/-- Both parabolic charts are fixed across the residual occurrences. -/
def Paired (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∃ D : Position E e (R.model q) (R.model p), ∀ j : (B.packet q.residual).Occ,
    let y := (B.packet q.residual).toSupport j
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h j))
    AtClasses p q R D ho y c

end OrderedPacketPositions

set_option maxHeartbeats 4200000 in
/-- On a finite length induction the unit and composition laws suffice
for bijectivity. Apply this to the two actual operators in opposite charts. -/
def OrderedPacketPositionsStatement : Prop :=
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} (R : T.Operators),
    (∀ {x : Key K} (p : B.Presentation x) (c : p.Class),
      (SmoothRep.of _ (R.adm p c).1).HasFiniteLength →
      R.NormalizedUnit p c → ∀ Z : R.Translates p c, Z.Composes →
      ∀ w : p.Word, Function.Bijective (R.selfMap p w c)) ∧
    (OrderedPositionsStatement.{g,r} → OrderedSectionsStatement.{g,max (g+1) r} →
      OrderedCoefficientsStatement.{g,r} →
      ∀ (ho : RationalAubertOppositeInductionStatement.{g,r})
        {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
        (X : B.AubertRow I x) (p : B.Presentation x)
        (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original)
        (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
        {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
        {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
        (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} B S),
        (p.t = 1 →
          Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z} A R p) ∧
          Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z} A R q)) →
        OrderedPacketPositions.Paired X p Y q R h e₀ E ho →
        Comparisons X p Y q R h e₀ E ho)

end Langlands.Endoscopy.CoTempered
