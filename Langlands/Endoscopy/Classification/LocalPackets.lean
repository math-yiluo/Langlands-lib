import Langlands.Endoscopy.Classification.Induction
import Langlands.Endoscopy.ECR.Relations
import Langlands.Endoscopy.ECR.SupportedBranching
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Local packet tables and endoscopic comparisons for classical parameters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis Packet Parameter Parameter.LocalKind

universe u v w i g r o a t

/-- A group of local points with a test measure and algebraic identity component. -/
structure LocalGroup where
  X : Type g
  [grp : Group X]
  [top : TopologicalSpace X]
  [tg : IsTopologicalGroup X]
  [t2 : T2Space X]
  [lc : LocallyCompactSpace X]
  [td : TotallyDisconnectedSpace X]
  [meas : MeasurableSpace X]
  [borelSpace : BorelSpace X]
  haar : Measure X
  [isHaar : haar.IsHaarMeasure]
  identity : OpenSubgroup X

attribute [instance] LocalGroup.grp LocalGroup.top LocalGroup.tg LocalGroup.t2 LocalGroup.lc
  LocalGroup.td LocalGroup.meas LocalGroup.borelSpace LocalGroup.isHaar

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- Admissible irreducible isomorphism classes, with no unitarity restriction. -/
abbrev Irr := {c : SmoothRep.IrreducibleIsoClass.{0,g,r} ℂ L.X //
  IsAdmissible c.exists_eq.choose.representation}

abbrev model (c : L.Irr) := c.val.exists_eq.choose

def theta (c : L.Irr) : Distribution L.X :=
  Character.distribution L.haar (L.model c).representation c.property

def Tempered (c : L.Irr) : Prop :=
  letI := borel (L.X ⧸ Subgroup.center L.X)
  haveI : BorelSpace (L.X ⧸ Subgroup.center L.X) := ⟨rfl⟩
  IsTemperedModCenter (L.model c).representation Measure.haar

def Unitary (c : L.Irr) : Prop := IsUnitarizable (L.model c).representation
end LocalGroup

structure Points (C : ECR.Catalog.{u,v,w}) where
  group : C.G → LocalGroup.{g}
  connected : ∀ H, C.kind H ≠ .evenO → ∀ x, x ∈ (group H).identity

/-- Use full Schwartz–Bruhat spaces and the specified Haar measures. -/
abbrev Points.spectrum {C : ECR.Catalog.{u,v,w}} (Y : Points.{u,v,w,g} C) :
    ECR.Spectrum.{u,v,w,g,max g (r+1)} C where
  Point H := (Y.group H).X
  inIdentity H x := x ∈ (Y.group H).identity
  connected := Y.connected
  test H f := f ∈ schwartzBruhatSubmodule (Y.group H).X
  Irr H := LocalGroup.Irr.{g,r} (Y.group H)
  theta H c f := (Y.group H).theta c f

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Only the unitary row changes the coefficient field of the standard parameter. -/
def Index.extension {Q : Type*} : Index Q → Option Q
  | .unitary q _ => some q
  | _ => none

def Index.kind {Q : Type*} : Index Q → ECR.Kind
  | .oddSO _ => .oddSO
  | .sp _ => .symplectic
  | .evenO _ _ _ => .evenO
  | .unitary _ _ => .unitary

structure Key (K : Option (Quadratic W)) where
  G : Index (Quadratic W)
  field_eq : G.extension = K
  ψ : G.Param

abbrev Index.key (G : Index (Quadratic W)) (ψ : G.Param) : Key G.extension :=
  ⟨G, rfl, ψ⟩

variable {K : Option (Quadratic W)}

/-- Decompositions and proposed packets over one coefficient field. -/
structure PacketTable (K : Option (Quadratic W)) where
  C : ECR.Catalog.{u,v,w}
  Y : Points.{u,v,w,g} C
  index : C.G → Index (Quadratic W)
  unique : Function.Injective index
  kind : ∀ H, C.kind H = (index H).kind
  components : ∀ H, 0 < (index H).degree →
    (Y.group H).identity.toSubgroup.index = (C.kind H).index
  P : Key K → ECR.Parameter.{u,v,w,i} C
  faithful : Function.Injective P
  group_eq : ∀ x, index (P x).group = x.G
  degree : ∀ x, C.dimension (P x).blocks = x.G.degree
  twist_dim : ∀ η, C.character η → ∀ b, C.dim (C.twist η b) = C.dim b
  twist_arthur : ∀ η, C.character η → ∀ b, C.arthurDim (C.twist η b) = C.arthurDim b
  block : ∀ (G : Index (Quadratic W)), G.extension = K →
    ∀ b : C.Block, ARep nonarchimedean G.Weil (C.dim b)
  packet : ∀ x, ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o}
    (Points.spectrum.{u,v,w,g,r} Y) (P x)

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K)

abbrev S := Points.spectrum.{u,v,w,g,r} B.Y
abbrev group (x : Key K) := B.Y.group (B.P x).group

/-- Compare with the matrices of the input class, counting multiplicities. -/
def Presents (x : Key K) : Prop :=
  (∃ ρ, aClassOf ρ = x.ψ.val ∧ ∀ z,
    Matrix.trace (ρ.val z).val =
      ((B.P x).blocks.map fun b => Matrix.trace ((B.block x.G x.field_eq b).val z).val).sum) ∧
  (x.G.Tempered x.ψ ↔ ∀ b ∈ (B.P x).blocks, B.C.arthurDim b = 1)

/-- Evaluate at a full representative, including outside `A⁺`. -/
def sign (x : Key K) (j : (B.packet x).Occ) (s : A (B.P x).I) : ℂ :=
  (B.packet x).pairing j ((B.P x).family.centralRelations.mkQ s)

def Paired (x : Key K) : Prop := B.Presents x ∧
  ∀ j s, B.sign x j s = 1 ∨ B.sign x j s = -1

def TemperedMembers (x : Key K) : Prop :=
  ∀ j, (B.group x).Tempered ((B.packet x).label j)

def UnitaryMembers (x : Key K) : Prop :=
  ∀ j, (B.group x).Unitary ((B.packet x).label j)

/-- A factor at an actual key of the same table. -/
structure Side (x : Key K) (M : Multiset B.C.Block) where
  key : Key K
  factor : (B.P x).Factor M
  eq : B.P key = factor.param

/-- The ordered twists and the particular induced embedding at a representative. -/
structure Choice (T : ECR.Transfer.{u,v,w,g,max g (r+1),a} B.S)
    (x : Key K) (s : A (B.P x).I) where
  pos : B.Side x ((B.P x).plus s)
  neg : B.Side x ((B.P x).minus s)
  xi : T.Embedding (B.P x).group pos.factor.param.group neg.factor.param.group
  induced : T.induced _ _ _ pos.factor.eta neg.factor.eta xi

/-- No independent choice of packets on the factors. -/
def endoscopic {T : ECR.Transfer.{u,v,w,g,max g (r+1),a} B.S}
    {x : Key K} {s : A (B.P x).I} (D : B.Choice T x s) :
    ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S (B.P x) s where
  split := ⟨D.pos.factor, D.neg.factor⟩
  posPacket := D.pos.eq ▸ B.packet D.pos.key
  negPacket := D.neg.eq ▸ B.packet D.neg.key
  transfer := T
  xi := D.xi
  induced := D.induced

/-- Extra conclusions for the determinant comparison. These are independent
of the definition of either distributional identity. -/
abbrev Action (x : Key K) (d : B.S.DetTwist (B.P x).group) := d.PacketAction (B.packet x)

def PairingBijection (x : Key K) : Prop := Function.Bijective (B.packet x).pairing

def Independent (x : Key K) : Prop := LinearIndependent ℂ (B.S.theta (B.P x).group)

/-- A chart on the twisted coset, with the prescribed extension operator on
the GL representation and the matching relation for the principal embedding. -/
structure PrincipalData (x : Key K) where
  glGroup : LocalGroup.{g}
  rep : LocalGroup.Irr.{g,r} glGroup
  extension : (glGroup.model rep) ≃ₗ[ℂ] (glGroup.model rep)
  twist : MulAut glGroup.X
  intertwines : ∀ z v, extension ((glGroup.model rep).representation z v) =
    (glGroup.model rep).representation (twist z) (extension v)
  Embedding : Type a
  principal : Embedding
  matching : Embedding → SchwartzBruhat glGroup.X → B.S.ConnectedTest (B.P x).group → Prop

def principal {x : Key K} (D : B.PrincipalData x) : ECR.Principal B.S (B.P x) where
  Coset := D.glGroup.X
  test f := f ∈ schwartzBruhatSubmodule D.glGroup.X
  extendedTheta f := BaseChange.twistedDistribution D.glGroup.haar
    (D.glGroup.model D.rep).representation D.rep.property D.extension.toLinearMap f
  Embedding := D.Embedding
  principal := D.principal
  matching := D.matching

/-- The specified transfers for the table. An ordered choice is supplied at every
representative, even if different representatives have the same component class. -/
structure Transfers where
  gl : ∀ x, PrincipalData.{u,v,w,i,g,r,o,a} B x
  transfer : ECR.Transfer.{u,v,w,g,max g (r+1),a} B.S
  choice : ∀ x s, B.Choice transfer x s

namespace Transfers
variable {B} (D : B.Transfers)

abbrev L (x : Key K) := B.principal (D.gl x)
abbrev E (x : Key K) (s : A (B.P x).I) := B.endoscopic (D.choice x s)

def ECR1 (x : Key K) : Prop := ECR.ECR1Statement (B.packet x) (D.L x)

def ECR2 (x : Key K) : Prop := ∀ s, ECR.ECR2Statement (B.packet x) (D.E x s)

end Transfers
end PacketTable
end Langlands.Endoscopy.Classification
