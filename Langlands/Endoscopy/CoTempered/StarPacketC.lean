import Langlands.Endoscopy.Classification.LocalIndependence
import Langlands.Endoscopy.CoTempered.MixedCase
import Langlands.Endoscopy.CoTempered.StarTests

/-! # The smaller mixed group in case (c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.Transfers.Operators
open Packet Parameter MixedReplacement MainDiagram
open scoped Classical
universe u g r i o w t v k a l n f j₁ b e j m s

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {x y z : Key K} {W : Type w}

/-- Character and intertwining relations used below the original ambient degree. -/
def StarMixedFacts (R : D.Operators) (x : Key K) : Prop :=
  ∀ y : Key K, y.G.degree ≤ x.G.degree → B.Paired y ∧ B.Independent y ∧ D.ECR2 y ∧ R.ALIR y

/-- Standard modules, diagonal packets, and realized inductions on the smaller
side of §7.6. The dual presentation has the same ambient group. -/
structure StarMixedModels (R : D.Operators) (p : B.Presentation x) (N : p.Counts)
    (q : B.Presentation y) (H : q.Counts) (h : B.Presentation z) (L : h.Counts)
    (M : MixedBlocks W) where
  group : y.G = x.G
  J : MixedAubert.Comparison p N q H
  F : MixedHead.Family B h.residual q.residual
  V' : MixedHead.Family B z y
  d : Key K
  e : Key K
  groupD : d.G = q.residual.G
  groupE : e.G = y.G
  T : MixedHead.Comparison h.residual q.residual d D M F
  U : MixedHead.Comparison z y e D { M with base := M.extend M.base } V'
  modules : MixedRealization.Data R q h L d M F T V'
  tempD : B.TemperedMembers d
  tempE : B.TemperedMembers e
  inner : R.Realizes h L
  dual : R.Realizes q H
  order : MixedFiniteAction.{t,v,k,i,g,r,o,a} R p

/-- Read all the character inputs and (A-LIR) on the smaller group and its
residual group. Only the original splitting remains to be specified. -/
def StarMixedModels.action {R : D.Operators} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts} {M : MixedBlocks W}
    (A : StarMixedModels R p N q H h L M) (real : R.Realizes p N) (F : StarMixedFacts R x) :
    MixedAction R p N q H h L M := by
  have hy : y.G.degree ≤ x.G.degree := le_of_eq (congrArg Index.degree A.group)
  have hq : q.residual.G.degree ≤ x.G.degree := by have := q.balance; omega
  exact {
    J := A.J, F := A.F, V := A.V', d := A.d, e := A.e, T := A.T, U := A.U, modules := A.modules
    tempD := A.tempD, tempE := A.tempE
    pairedD := (F A.d (by rw [A.groupD]; exact hq)).1
    pairedE := (F A.e (by rw [A.groupE]; exact hy)).1
    independent₀ := (F _ hq).2.1, independent := (F _ hy).2.1
    transfer₀ := (F _ hq).2.2.1, transfer := (F _ hy).2.2.1
    inner := A.inner, dual := A.dual, realize := real
    paired := (F x le_rfl).1, characters := (F x le_rfl).2.1
    ecr := (F x le_rfl).2.2.1, alir := (F x le_rfl).2.2.2, order := A.order }

set_option maxHeartbeats 1500000 in
/-- The three presentations of the mixed comparison with a column on the
chosen occurrence, before specializing the diagram or using (A-LIR). -/
structure StarLiftC (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) where
  x : Key K
  y : Key K
  z : Key K
  p : (L.table K).Presentation x
  N : p.Counts
  occ : N.Occ
  q : (L.table K).Presentation y
  H : q.Counts
  h : (L.table K).Presentation z
  counts : h.Counts
  dual : W → W
  fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1
  glFixed : dual c.X.block = c.X.block
  X : StarData.{u,g,max g r,i,o}
  expansion : MixedGamma.Expansion c.X C X
  T : StarKeyData X (L.table K) p
  mark : StarMarked (L.ops K) S T N occ
  paired : X.I.act.IntertwiningMap X.I.act
  operator : HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
    (((L.table K).packet p.residual).toSupport occ.1)).selfMap
  column : StarColumn mark.hnt paired
  paths : StarPathsAt.{u,g,max g r,i,o,t,v,k,a,b,e,j,m,s} L p T column.maps
  gl : p.gl T.j = c.pres.gl c.T.j
  types : ∀ b, (L.table K).C.goodType ((L.table K).P x).group b ↔
    (L.table K).C.goodType ((L.table K).P c.key).group b
  residual : X.residual = c.X.D.residual
  generator : HEq X.eτ c.X.D.eτ
  degree : p.residual.G.degree = MixedReplacement.degree c.X.dim
    (MixedShift.replacement c.X C dual (fixed _ (C.mem C.d le_rfl C.dt rfl)) glFixed).blocks.residual
  models : StarMixedModels (L.ops K) p N q H h counts
    (MixedShift.replacement c.X C dual (fixed _ (C.mem C.d le_rfl C.dt rfl)) glFixed).blocks
  same : ∀ F : StarMixedFacts (L.ops K) x,
    (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (MixedCase.Same.{u,g,max g r,i,o,w,t,v,k,a,l,n,f,j₁}
      c C X expansion occ (models.action mark.realizes F))

/-- The comparisons, diagram and operator statements used for the mixed step. -/
structure StarCaseCLemmas : Prop where
  mixed : MixedCaseStatement.{u,g,max g r,i,o,w,t,v,k,a,l,n,f,j₁}
  replacement : MixedReplacementStatement.{w}
  action : MixedActionStatement.{t,v,k,i,g,max g r,o,a,w}
  head : MixedHeadStatement.{t,v,k,i,g,max g r,o,a,w}
  realize : MixedRealizationStatement.{t,v,k,i,g,max g r,o,a,w}
  aubert : MixedAubertStatement.{t,v,k,i,g,max g r,o,w,i,o,o,o,o}
  order : FiniteActionOrderStatement.{t,v,k,i,g,max g r,o,a,i}
  acts : ActsOfALIRStatement.{t,v,k,i,g,max g r,o,a}
  sign : MixedSignStatement.{u,t,v,k,i,g,max g r,o,a,n}
  transition : MixedTransitionStatement.{u,n,n,n}
  cross : MixedCrossStatement.{u}
  pairing : MixedPairingStatement.{t,v,k,i,g,max g r,o,a}
  rank : MixedRankStatement.{u,w}
  split : MixedSplitStatement.{u,t,v,k,i,g,max g r,o,a,n,w}
  shift : MixedShiftStatement.{u,g,max g r,i,o,w,f,j₁}
  opposite : MixedOppositeStatement.{u,g,max g r,i,o,w}
  gamma : MixedGammaStatement.{u,g,max g r,i,o,w}
  initial : InitialZetaStatement
  raw : RawZetaStatement
  zeta : JacquetZetaStatement.{w}
  summand : StarSummandStatement.{u,g,max g r,i,o,t,v,k,a}
  independent : LocalIndependenceStatement.{t,v,k,i,g,max g r,o}
  diagram : StarDiagramStatement.{u,g,r,i,o,t,v,k,a,l,b,e,j,m,s}
  image : SelectedApplicationStatement.{u,g,r,i,o}
  standard : SelectedStandardStatement.{u,g,max g r,i,o,max g r}
  classicalDiagram : ClassicalDiagramStatement.{u,g,max g r,i,o,t,v,k,a,b,e,j,m,s}
  scalar : StarScalarStatement.{u,g,max g r,i,o}

/-- In case (c) the replacement strictly lowers the ambient degree. Use
Hypothesis 1.10.4 there and specialize the diagram on that same occurrence. -/
def StarPacketCStatement : Prop :=
  StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC → L.PacketInput c.key.G →
    ∀ A : StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,s} L c C,
    A.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X

end Langlands.Endoscopy.CoTempered
