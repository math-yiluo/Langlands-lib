import Langlands.Endoscopy.CoTempered.StarSelect
import Langlands.Endoscopy.CoTempered.GoodPartReduction

/-! # The scalar equation at the selected occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter
open scoped Classical

universe u g r i o w t v k a l d e h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {y : N.Occ}
    {T : StarKeyData D B p}

/-- A choice at the inducing occurrence with the field, the ordinary parameter
and the binary operator retained for the two paths of the diagram. -/
structure StarSelection (R : J.Operators) (N : p.Counts) {z : (B.packet p.residual).Occ}
    {A : StarInducing.{u,g,r,i,o,t,v,k} p} (Q : StarSource A S z) where
  s : N.Summand ((B.packet p.residual).label z)
  X : StarData.{u,g,r,i,o}
  key : StarKeyData X B p
  mark : StarMarked R S key N ⟨z,s⟩
  paired : X.I.act.IntertwiningMap X.I.act
  factors : X.factors = A.F
  index : key.j = A.j
  base : HEq key.base A.base
  gl : mark.ρ = Q.ρ
  segments : mark.hnt.m₀ = Q.m₀
  ordinary : mark.ordinary.key = Q.key
  occ : HEq mark.ordinary.occ Q.occ
  weil : HEq mark.ordinary.weil Q.weil
  segment : HEq mark.ordinary.segment Q.segment
  operator : HEq paired (R.blockOp p A.one A.j p.flipAll ((B.packet p.residual).toSupport z)).selfMap
  diagram : ∀ M : StarMaps X, M.paired = paired → StarAt R p N ⟨z,s⟩ key M

/-- Occurrence coordinates needed to start the good-parity induction. -/
def StarMarked.PureCoordinates (H : StarMarked R S T N y) (W : Type w)
    (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S) : Prop :=
  ok H ∧ ∃ A : StarGoodBlocks T,
    (∀ j k, (A.block j).base = (A.block k).base →
      B.C.arthurDim ((B.P p.residual).block j) % 2 =
      B.C.arthurDim ((B.P p.residual).block k) % 2) ∧
    Nonempty (W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E))

/-- Inputs to the removal of the bad part, with coordinates required on the
resulting good presentation only when such a presentation exists. -/
structure StarRemoval (H : StarMarked R S T N y) (W : Type w)
    (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S) where
  P : RemovedParameters H
  range : StandardRange B
  semisimple : ∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
    (matrixObject σ.val).representation.IsSemisimpleRepresentation
  induced : ∀ {z : Key K} (q : B.Presentation z), GoodPart p q →
    Nonempty (GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,h} H P q)
  endpoint : ∀ z : Key K, DeletesBad B x z → z.G = Index.splitEven 1 →
    (B.P z).blocks = {p.gl T.j} + {B.C.dualConj (p.gl T.j)} →
    D.b = 1 → B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
    Nonempty (EndpointInduction.{u,g,r,i,o,t,v,k,a,l,e} H P z)
  coordinates : ∀ Z : GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,h} H P,
    Z.Y.PureCoordinates W ok

/-- The equation for the highly non-tempered summand of the actual one-block
induction, allowing a nonempty bad part and the exceptional split plane. -/
def StarReductionStatement : Prop :=
  StarSelectStatement.{u,g,r,i,o,t,v,k,a,l} → HighlyNonTemperedExistenceStatement.{t,v,k,i,g,r,o,a,l} →
  GoodPartReductionStatement.{u,g,r,i,o,t,v,k,a,l,e,h} → SumGammaStatement.{u,u} →
  StarPacketFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,d} →
  StarInductionStatement.{u,g,r,i,o,w,d,max (u+1) (g+1) (r+1) (i+1) (o+1) w t k l} →
  StarChainStatement.{w,d} → StarScalarStatement.{u,g,r,i,o} →
  StarGoodBlocksStatement.{u,g,r,i,o,w,t,v,k} → GoodPartValuesStatement.{u,g,r,i,o,t,v,k} →
  StarMixedActionStatement.{u,g,r,i,o,t,v,k,a} → OneBlockStatement.{t,v,k,i,g,r,o,a} →
  StarSummandStatement.{u,g,r,i,o,t,v,k,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (W : Type w) [DecidableEq W] (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S),
    BlockTraceCatalog B → StarPacketSteps.{u,g,r,i,o,w,t,v,k,a,l,d} R S W ok →
    ∀ {x : Key K} {p : B.Presentation x} (N : p.Counts), R.Realizes p N →
    ∀ (z : (B.packet p.residual).Occ) (A : StarInducing.{u,g,r,i,o,t,v,k} p) (Q : StarSource A S z),
      ExistenceInputs N S Q.ρ A.F.a A.F.b →
      (∀ U : StarSelection R N Q, (B.P p.residual).bad = 0 → U.mark.PureCoordinates W ok) →
      (∀ U : StarSelection R N Q, (B.P p.residual).bad ≠ 0 →
        Nonempty (StarRemoval.{u,g,r,i,o,w,t,v,k,a,l,e,h} U.mark W ok)) →
      ∃ U : StarSelection R N Q, U.X.Equation

end Langlands.Endoscopy.CoTempered
