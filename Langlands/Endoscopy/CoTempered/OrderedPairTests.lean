import Langlands.Endoscopy.CoTempered.OrderedOppositeFlat
import Langlands.Endoscopy.CoTempered.OrderedPacketDual
import Langlands.Endoscopy.CoTempered.OrderedGeometryPair

/-! # One-block flat tests and the connected packet comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open OrderedConnected OrderedPositions OrderedPacketPositions OrderedGeometryPair
universe t v k i g r o a l f b d s z

namespace OrderedPairTests

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}

set_option maxHeartbeats 7200000 in
/-- Choose the parabolic and its two translates at the group level.
The residual classes are assigned using the same occurrence equivalence
as in the matched induction. -/
def Tests (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∃ (P : E.OppositeParabolicData) (u : (B.group X.swap.original).X) (v : (B.group x).X),
    Matches (R.model q) e u P.M P.U ∧
    Matches (R.model p) (ContinuousMulEquiv.refl _) v P.M P.oppositeU ∧
    ∀ D : Position E e (R.model q) (R.model p), D.P = P → D.source.k = u → D.target.k = v →
      (∀ m : D.P.M, ((R.model q).lift (D.k (D.m m)) : (B.group X.swap.original).X) =
          u * e m * u⁻¹ ∧ ((R.model p).lift (D.m m) : (B.group x).X) = v * m.val * v⁻¹) →
      ∀ j : (B.packet q.residual).Occ,
        let y := (B.packet q.residual).toSupport j
        let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h j))
        let U := coefficient R q y
        let V := coefficient R p c
        (p.t = 1 → D.FlatTest U V (w := R.lift q q.flipAll.toWeyl)
          (w' := R.lift p p.flipAll.toWeyl) (R.op q q.flipAll y) (R.op p p.flipAll c) ho) ∧
        (p.t ≠ 1 → OrderedPacketDual.Detects (D.P.realizeLevi D.m) (pull D.k U) V)

structure Lemmas : Prop where
  geometry : OrderedGeometryPairStatement.{g}
  dual : OrderedPacketDualStatement.{t,v,k,i,g,r,o,a}
  opposite : OrderedOppositeFlatStatement.{g,r}
  flat : OrderedFlatStatement.{g,r}
  compact : OrderedCompactStatement.{g,r}
  positions : OrderedPositionsStatement.{g,r}
  sections : OrderedSectionsStatement.{g,max (g+1) r}
  coefficients : OrderedCoefficientsStatement.{g,r}
  packet : OrderedPacketPositionsStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}

end OrderedPairTests

set_option maxHeartbeats 6600000 in
/-- The packet realizations give both normalized self-map conditions.
Only the generic parabolic model of the original side is needed beyond
one block. -/
def OrderedPairTestsStatement : Prop :=
  OrderedPairTests.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (ho : RationalAubertOppositeInductionStatement.{g,r})
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} B S),
    Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z} A R p) →
    (p.t = 1 → Nonempty (OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
      A R q)) →
    (p.t ≠ 1 → ∃ _ : NonarchimedeanGroup (B.group X.swap.original).X,
      Nonempty (R.model q).GenericModel) →
    OrderedPairTests.Tests X p Y q R h e₀ E ho →
    OrderedConnected.Comparisons X p Y q R h e₀ E ho

end Langlands.Endoscopy.CoTempered
