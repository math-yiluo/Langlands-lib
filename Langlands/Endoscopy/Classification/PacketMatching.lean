import Langlands.Endoscopy.Classification.AubertPacketRows
import Langlands.Endoscopy.Classification.OrderedMatching
import Langlands.Endoscopy.Classification.LocalIndexStatement
import Langlands.Endoscopy.Transfer.Conventions

/-! # Single-datum orbital tests for the two packet relations -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open scoped PointInstances

universe u v w i g r o a b

namespace Orbital
variable (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Rational rows with ordinary target and trivial twisting character. The scalar
is for the raw factor, so includes any twist determinant required by the convention.
The terms and scalar must be realized by the pinned Whittaker data. -/
structure Datum where
  X : SourceSpace F
  H : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine H.X.left]
  [affine : IsAffineHom H.X.hom]
  [finite : LocallyOfFiniteType H.X.hom]
  E : Auxiliary (Iso.refl H) (Iso.refl H)
  S : Stable E
  conv : S.Converges
  ordinary : Rational.Ordinary S
  trivial : X.D.ω = 1
  N : NormData X.α (Iso.refl H)
  A : Factors N X.D S
  measures : N.CompatibleMeasures X.D S
  reps : ∀ δ : N.rows E, N.Representatives E δ.val
  terms : Transfer.FactorTerms (N.Pairs E)
  scalar : ℂˣ
  normalized : ∀ z, N.twistRoot * (A.Δ z : ℂ) = (scalar : ℂ) * (terms.prime z : ℂ)

attribute [instance] Datum.aff Datum.affine Datum.finite

namespace Datum
variable {F} (m : Datum F)

abbrev SourceTest := SchwartzBruhat (rationalPoints m.X.G)
abbrev TargetTest := SchwartzBruhat (rationalPoints m.H)

/-- The original equation, on every transversal and including rows without matches. -/
def Whittaker (f : m.SourceTest) (h : m.TargetTest) : Prop :=
  Transfer.MatchesPrime m.N m.X.D m.S m.terms m.scalar f (Rational.test m.ordinary h)

/-- Stable and transferred orbital integrals with discriminants in the integrals. -/
def Equations (f : m.SourceTest) (h : m.TargetTest) : Prop :=
  ∀ δ : m.N.rows m.E, (m.S.tests m.conv).orbital δ.val (Rational.test m.ordinary h) =
    (m.A.matching m.X.d m.conv m.reps).row δ f

def stableSpace (central : m.S.CentralMeasures) (tori : m.S.TorusMeasures) : StableSpace F where
  H := m.H
  J := m.H
  θ := Iso.refl m.H
  φ := Iso.refl m.H
  E := m.E
  S := m.S
  s := m.conv
  coherent := m.measures.target
  central := central
  tori := tori

def localMatching (central : m.S.CentralMeasures) (tori : m.S.TorusMeasures) :
    LocalMatching m.X (m.stableSpace central tori) where
  N := m.N
  A := m.A
  measures := m.measures
  reps := m.reps

def principalData [CharZero F] : Rational.MatchingData m.N m.X.D m.S where
  factors := m.A
  compatible := m.measures
  trivial := m.trivial
  ordinary := m.ordinary
  sourceConverges := m.X.d
  targetConverges := m.conv
  reps := m.reps

end Datum

/-- The source of an ordered comparison is the coset of `rep`, written on the right. -/
structure Ordered (L P M : LocalGroup.{g}) where
  m : Datum F
  rep : L.X
  point : rationalPoints m.X.G ≃ₜ* (connected L).X
  twist : ∀ z, (point (rationalPoints.mapEquiv m.X.α z)).val = rep * (point z).val * rep⁻¹
  sourceMeasure : MeasurePreserving point m.X.D.dg (connected L).haar
  product : rationalPoints m.H ≃ₜ* ((connected P).X × (connected M).X)
  targetMeasure : MeasurePreserving product m.S.dg ((connected P).haar.prod (connected M).haar)

namespace Ordered
variable {F} {L P M : LocalGroup.{g}} (C : Ordered F L P M)

/-- Pull back the full test along `z ↦ point(z) rep`. -/
def source (f : SchwartzBruhat L.X) : C.m.SourceTest :=
  Hecke.TestFunction.pullback C.point.toHomeomorph
    (restrict L (Hecke.TestFunction.rightTranslate C.rep f))

/-- Actual tensor on the two connected subgroups in the indicated order. -/
def target (p : SchwartzBruhat P.X) (n : SchwartzBruhat M.X) : C.m.TargetTest :=
  Hecke.TestFunction.pullback C.product.toHomeomorph
    (SchwartzBruhat.tensor (restrict P p) (restrict M n))

/-- The normalized equations read only the restriction of the table tensor.
No decomposition into pure tensors is needed in this predicate. -/
def Matches (f : SchwartzBruhat L.X) (k : P.X × M.X → ℂ) : Prop :=
  ∃ h : C.m.TargetTest, (∀ z, h z = k ((C.product z).1.val, (C.product z).2.val)) ∧
    C.m.Equations (C.source f) h

end Ordered

/-- Actual twisted GL coordinates and the identity subgroup of the classical group. -/
structure Principal (L P : LocalGroup.{g}) (θ : MulAut L.X) where
  m : Datum F
  point : rationalPoints m.X.G ≃ₜ* L.X
  twist : ∀ z, point (rationalPoints.mapEquiv m.X.α z) = θ (point z)
  sourceMeasure : MeasurePreserving point m.X.D.dg L.haar
  group : rationalPoints m.H ≃ₜ* (connected P).X
  targetMeasure : MeasurePreserving group m.S.dg (connected P).haar

namespace Principal
variable {F} {L P : LocalGroup.{g}} {θ : MulAut L.X} (C : Principal F L P θ)

abbrev source := Hecke.TestFunction.pullback C.point.toHomeomorph

def target (h : SchwartzBruhat P.X) : C.m.TargetTest :=
  Hecke.TestFunction.pullback C.group.toHomeomorph (restrict P h)

def sourceChart : OrbitChart (Rational.group C.m.X.D.dg) L
    (rationalPoints.mapEquiv C.m.X.α) θ :=
  ⟨C.point,C.twist,C.sourceMeasure.map_eq⟩

def targetChart : OrbitChart (Rational.group C.m.S.dg) (connected P) 1 1 :=
  ⟨C.group,fun _ => rfl,C.targetMeasure.map_eq⟩

/-- Full-stabilizer principal rows with the twist determinant. -/
def Matches [CharZero F] (f : SchwartzBruhat L.X) (h : SchwartzBruhat P.X) : Prop :=
  ∀ r ∈ Rational.rows C.m.A C.m.trivial C.m.X.d C.m.ordinary C.m.conv C.m.reps,
    r.Matches (C.source f) (C.target h)

end Principal

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- A principal embedding and an ordered embedding are indexed separately. -/
structure PrincipalIndex where
  key : Key K
  embedding : (D.gl key).Embedding

structure OrderedIndex where
  G : B.C.G
  H : B.C.G
  J : B.C.G
  embedding : D.transfer.Embedding G H J

/-- Specify geometric data once per embedding. Entries outside the domain of the
charts keep their original matching relation. -/
structure Atlas (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
  principal : ∀ j : PrincipalIndex D,
    Option (Principal F (D.gl j.key).glGroup (B.group j.key) (D.gl j.key).twist)
  ordered : ∀ j : OrderedIndex D,
    Option (Ordered F (B.Y.group j.G) (B.Y.group j.H) (B.Y.group j.J))

variable {D} {x : Key K} {s : A (B.P x).I}

namespace Atlas
variable {F} (U : Atlas F D)

def empty : Atlas F D := ⟨fun _ => none, fun _ => none⟩

def ordRelation (j : OrderedIndex D) :
    B.S.Test j.G → (B.S.Point j.H × B.S.Point j.J → ℂ) → Prop :=
  match U.ordered j with
  | some O => O.Matches
  | none => D.transfer.matching j.G j.H j.J j.embedding

def glRelation [CharZero F] (j : PrincipalIndex D) :
    SchwartzBruhat (D.gl j.key).glGroup.X → B.S.ConnectedTest (B.P j.key).group → Prop :=
  match U.principal j with
  | some P => fun f h => P.Matches f h.val
  | none => (D.gl j.key).matching j.embedding

def transfer : ECR.Transfer.{u,v,w,g,max g (r+1),a} B.S :=
  { D.transfer with matching := fun G H J e => U.ordRelation ⟨G,H,J,e⟩ }

def lift (c : B.Choice D.transfer x s) : B.Choice U.transfer x s :=
  ⟨c.pos, c.neg, c.xi, c.induced⟩

def lower (c : B.Choice U.transfer x s) : B.Choice D.transfer x s :=
  ⟨c.pos, c.neg, c.xi, c.induced⟩

/-- Matching is independent of the choice function. -/
def table [CharZero F] : Transfers.{u,v,w,i,g,r,o,a} B where
  gl y := { D.gl y with matching := fun e => U.glRelation ⟨y,e⟩ }
  transfer := U.transfer
  choice y t := U.lift (D.choice y t)

end Atlas

/-- Prescribe the entry at one representative without changing either matching
predicate, any other choice or any packet. -/
def select (D : B.Transfers.{u,v,w,i,g,r,o,a}) (c : B.Choice D.transfer x s) :
    B.Transfers.{u,v,w,i,g,r,o,a} :=
  { D with choice := Function.update D.choice x (Function.update (D.choice x) s c) }

/-- Only a pair of rational charts is needed, even if the transfer table has many
other entries. The coset is selected before passing to the component quotient. -/
structure Charts (D : B.Transfers.{u,v,w,i,g,r,o,a}) (c : B.Choice D.transfer x s) where
  atlas : Atlas F D
  gl : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist
  ord : Ordered F (B.group x) (B.Y.group c.pos.factor.param.group)
    (B.Y.group c.neg.factor.param.group)
  principalAt : atlas.principal ⟨x,(D.gl x).principal⟩ = some gl
  orderedAt : atlas.ordered
    ⟨(B.P x).group,c.pos.factor.param.group,c.neg.factor.param.group,c.xi⟩ = some ord
  component : B.C.kind (B.P x).group = .evenO →
    (ord.rep ∈ (B.group x).identity ↔ s ∈ (B.P x).family.plus)

variable {F} {c : B.Choice D.transfer x s}
namespace Charts
variable (C : Charts F D c)

/-- A pair of charts can always be installed without a global choice of coordinates. -/
def single (D : B.Transfers.{u,v,w,i,g,r,o,a}) (c : B.Choice D.transfer x s)
    (P : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist)
    (O : Ordered F (B.group x) (B.Y.group c.pos.factor.param.group)
      (B.Y.group c.neg.factor.param.group))
    (h : B.C.kind (B.P x).group = .evenO →
      (O.rep ∈ (B.group x).identity ↔ s ∈ (B.P x).family.plus)) : Charts F D c where
  atlas := {
    principal := Function.update (Atlas.empty (F := F) (D := D)).principal
      ⟨x,(D.gl x).principal⟩ (some P)
    ordered := Function.update (Atlas.empty (F := F) (D := D)).ordered
      ⟨(B.P x).group,c.pos.factor.param.group,c.neg.factor.param.group,c.xi⟩ (some O) }
  gl := P
  ord := O
  principalAt := Function.update_self _ _ _
  orderedAt := Function.update_self _ _ _
  component := h

abbrev table [CharZero F] := select C.atlas.table (C.atlas.lift c)

/-- The ordered datum read using the table's new matching equations. -/
abbrev datum := B.endoscopic (C.atlas.lift c)

abbrev glMatch (f : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group) :=
  C.gl.m.Whittaker (C.gl.source f) (C.gl.target h.val)

abbrev ordMatch (f : B.S.Test (B.P x).group) (h : (B.endoscopic c).Tests) :=
  C.ord.m.Whittaker (C.ord.source f) (C.ord.target h.1.val h.2.val)

/-- ECR1 on the actual subgroup convention. -/
def PrincipalIdentity : Prop :=
  ∀ f h, C.glMatch f h → (D.L x).extendedTheta f =
    B.pointDistribution (B.P x) (B.packet x) 0 h.val

/-- ECR2 with the chosen side packets, the full supported test and the subgroup indices. -/
def OrderedIdentity : Prop :=
  ∀ f, B.S.Support (B.P x) s f → ∀ h, C.ordMatch f h →
    B.pointProduct (B.endoscopic c) h = B.pointDistribution (B.P x) (B.packet x) s f

end Charts

/-- Reconstruct an admissible side at a key with the same block multiset. This avoids
requiring literal equality of occurrence types of different decompositions. -/
def side {M : Multiset B.C.Block} (p : (B.P x).Factor M) (y : Key K)
    (hb : (B.P y).blocks = p.param.blocks) : B.Side x M :=
  ⟨y, { p with param := B.P y, twisted := hb.trans p.twisted }, rfl⟩

/-- Prescribe any two twisted factors and the embedding they induce. Only coverage
of these two twisted multisets by keys of this table is required. -/
def prescribe (D : B.Transfers.{u,v,w,i,g,r,o,a}) (p : (B.P x).Split s)
    (y z : Key K) (hp : (B.P y).group = p.pos.param.group)
    (hn : (B.P z).group = p.neg.param.group) (bp : (B.P y).blocks = p.pos.param.blocks)
    (bn : (B.P z).blocks = p.neg.param.blocks)
    (e : D.transfer.Embedding (B.P x).group p.pos.param.group p.neg.param.group)
    (he : D.transfer.induced _ _ _ p.pos.eta p.neg.eta e) : B.Choice D.transfer x s := by
  let a : {ξ : D.transfer.Embedding (B.P x).group (B.P y).group (B.P z).group //
      D.transfer.induced _ _ _ p.pos.eta p.neg.eta ξ} := by
    rw [hp,hn]
    exact ⟨e,he⟩
  exact ⟨side p.pos y bp, side p.neg z bn, a.val, a.property⟩


/-- Point coordinates for the isometries of the zero space. -/
def ZeroAction (F : Type b) [Field F] (B : PacketTable.{u,v,w,i,g,r,o} K) : Prop :=
  ∀ H, B.index H = Index.splitEven 0 →
    Nonempty ((B.Y.group H).X ≃* ((Fin 0 → F) ≃ₗ[F] (Fin 0 → F)))

/-- All tests of each identity component occur, represented by zero extensions. -/
def ConnectedConversion (B : PacketTable.{u,v,w,i,g,r,o} K) : Prop :=
  ∀ H, Function.Bijective (fun h : B.S.ConnectedTest H => restrict (B.Y.group H) h.val)

/-- Comparison at the prescribed embeddings with both subgroup and row normalization. -/
def PacketMatchingStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}, ZeroAction F B →
    B.TrivialEndpoint ∧ ConnectedConversion B ∧
    ∀ (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I),
    (∀ (U : Atlas F D) (c : B.Choice U.transfer x s), U.lift (U.lower c) = c) ∧
    ∀ (c : B.Choice D.transfer x s) (C : Charts F D c),
      C.table.E x s = C.datum ∧
      Function.Bijective (fun f : {f : B.S.Test (B.P x).group // B.S.Support (B.P x) s f} =>
        C.ord.source f.val) ∧
      (∀ f h, (C.table.L x).matching (C.table.L x).principal f h ↔ C.glMatch f h) ∧
      (∀ f h, C.datum.Matches f h ↔ C.ordMatch f h) ∧
      C.atlas.table.UsesMatchingData x C.gl.m.principalData C.gl.sourceChart C.gl.targetChart ∧
      (C.atlas.table.row.ECR1 x ↔ C.PrincipalIdentity) ∧
      (D.choice x s = c → C.atlas.table.row.ECR2 x → C.OrderedIdentity) ∧
      (C.table.row.ECR2 x → C.OrderedIdentity ∧
        ∀ f, B.S.Support (B.P x) s f → ∀ h k, C.ordMatch f h → C.ordMatch f k →
          B.pointProduct (B.endoscopic c) h = B.pointProduct (B.endoscopic c) k)

end Orbital
end Langlands.Endoscopy.Classification.PacketTable
