import Langlands.Endoscopy.CoTempered.GoodPartLift
import Langlands.Endoscopy.CoTempered.GoodPartMarked
import Langlands.Endoscopy.CoTempered.EmptyGoodParameter
import Langlands.Endoscopy.CoTempered.SegmentFormula

/-! # Deleting all inducing blocks at the split-plane endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Langlands.VirtualRepresentation.Weil Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l e

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}

/-- Block parameters and GL segment coordinates for the removed half of
the inducing parameter, shared by the two induction calculations. -/
structure RemovedParameters (Q : StarMarked R S T N j) where
  b : ℕ
  d : HalfMultisegment Λ
  G : S.GLModel b d
  blocks : BlockParameters B D.factors.lift
  L : B.C.Block → HalfMultisegment Λ
  idx : HalfSegment Λ → B.C.Block
  presents : B.Presents p.residual
  ordinary : B.Presents Q.ordinary.key
  compatible : blocks.Compatible p.residual T.field₀.move
  compatible' : blocks.Compatible Q.ordinary.key Q.ordinary.coord.move
  segments : SegmentCoordinates S D.factors.lift Q.ordinary.weil Q.ordinary.segment
  strings : ∀ A : SegmentParameters S D.factors.lift, A.rep = Q.ordinary.segment →
    ∀ j ∈ (B.P p.residual).bad, blocks.String A j (L j)
  removed : d = (B.P p.residual).bad.bind L
  central : ∀ s ∈ centralPart d, ∀ w,
    character (blocks.piece (idx s)).2 w = character (Q.ordinary.segment s) w

/-- At the endpoint the smaller ambient and smaller tempered packet are the
same packet. Only these two vertical inductions are needed. -/
structure EndpointInduction (Q : StarMarked R S T N j) (P : RemovedParameters Q)
    (y : Key K) where
  F : InfinitesimalData.{t,v,k,e} B.C
  dual : B.Duality
  γ : (S.linear P.b).Irr.{g,r}
  head : P.G.Head γ
  vertical : VerticalInduction P.G (B.group x) (B.group y) (B.group T.τ) (B.group y)
  ambient : AubertInduction B F dual x y vertical.full γ
  empty : ∀ c, S.IsStandardModule ((B.packet y).label c) 0 ((B.packet y).label c)
  unique : StandardUnique S (B.group x) (B.group T.τ)
  temp : B.TemperedSubset T.τ
  f : (B.P y).family.Full →+ (B.P T.τ).family.Full
  gen : ∀ l r, (B.P T.τ).block l = (B.P y).block r →
    f ((B.P y).family.gen r) = (B.P T.τ).family.gen l
  V : (B.group y).Irr.{g,r} → (B.group T.τ).Irr.{g,r} →₀ ℂ
  split : ∀ c, SplitClass.{g,r,_,o} (B.group T.τ)
    (vertical.central.ind ((B.packet y).label c)) (V ((B.packet y).label c))
  branch : (B.packet y).Branching (B.packet T.τ) f V
  includes : (centralPart P.d).map P.idx + (centralPart P.d).map (B.C.dualConj ∘ P.idx) ≤
    (B.P Q.ordinary.key).blocks

/-- Direct conclusion when the good inducing dimension is zero and the
retained GL block has Arthur length one. -/
def GoodPartEndpointStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}
    (Q : StarMarked R S T N j) (P : RemovedParameters Q),
    BlockTraceCatalog B → DeletesBad B x y → D.b = 1 →
    B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
    EndpointInduction.{u,g,r,i,o,t,v,k,a,l,e} Q P y →
    (∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
    Q.hnt.m₀ = S.positive P.d ∧ SamePairing B x T.τ T.ambientOcc T.residualOcc ∧
    lClassOf (associatedArtinRep D.factors.ψ₀) = lClassOf D.factors.φπ₀ ∧
    (∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1) ∧ D.Equation

end Langlands.Endoscopy.CoTempered
