import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Actual component indices and the even orthogonal endpoint -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The zero-dimensional split orthogonal space has trivial isometry group. -/
def TrivialEndpoint : Prop :=
  ∀ H, B.index H = Index.splitEven 0 → Subsingleton (B.Y.group H).X

abbrev pointIndex (H : B.C.G) := (B.Y.group H).identity.toSubgroup.index

/-- Ratio of the row index to the subgroup index for a realized table. -/
def correction (H : B.C.G) : ℂ := if B.index H = Index.splitEven 0 then 2 else 1

/-- The inverse change of tensor coordinates, from row to subgroup normalization. -/
def tensorRatio (G H J : B.C.G) : ℂ := B.correction G / (B.correction H * B.correction J)

/-- Scalar multiplication on connected tests in zero-extension coordinates. -/
def scale (H : B.C.G) (z : ℂ) (f : B.S.ConnectedTest H) : B.S.ConnectedTest H :=
  ⟨z • (f.val : SchwartzBruhat (B.Y.group H).X), by
    intro x hx
    change z * f.val.val x = 0
    rw [f.property x hx, mul_zero]⟩

/-- Packet value with the actual subgroup index, on an arbitrary full test. -/
def pointDistribution (P : ECR.Parameter.{u,v,w,i} B.C)
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (s : A P.I) (f : B.S.Test P.group) : ℂ :=
  (↑(B.pointIndex P.group) : ℂ)⁻¹ *
    ∑ j : π.Occ, π.pairing j (P.family.centralRelations.mkQ (s + P.sArthur)) *
      B.S.theta P.group (π.label j) f

/-- The two endoscopic factors each use their own subgroup index. -/
def pointProduct {P : ECR.Parameter.{u,v,w,i} B.C} {s : A P.I}
    (E : ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s) (h : E.Tests) : ℂ :=
  B.pointDistribution E.split.pos.param E.posPacket 0 h.1.val *
  B.pointDistribution E.split.neg.param E.negPacket 0 h.2.val

namespace Transfers
variable {B} (D : Transfers.{u,v,w,i,g,r,o,a} B)

/-- Express given matching relations in row coordinates. Keep the GL and full
ambient tests fixed, changing the connected test and the tensor respectively. -/
def row : Transfers.{u,v,w,i,g,r,o,a} B where
  gl x := { D.gl x with
    matching := fun e f h =>
      (D.gl x).matching e f (B.scale _ (B.correction (B.P x).group)⁻¹ h) }
  transfer := { D.transfer with
    matching := fun G H J e f t =>
      D.transfer.matching G H J e f (B.tensorRatio G H J • t) }
  choice x s := ⟨(D.choice x s).pos, (D.choice x s).neg,
    (D.choice x s).xi, (D.choice x s).induced⟩

def PointECR1 (x : Key K) : Prop :=
  let L := D.L x
  ∀ f h, L.matching L.principal f h →
    L.extendedTheta f = B.pointDistribution (B.P x) (B.packet x) 0 h.val

def PointECR2 (x : Key K) : Prop :=
  ∀ s f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
    B.pointProduct (D.E x s) h = B.pointDistribution (B.P x) (B.packet x) s f

namespace Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)

/-- Only matching changes. In particular the extension operators remain fixed. -/
def row : D.row.Operators where
  linear := R.linear
  model := R.model
  lift := R.lift
  adm := R.adm
  normalized := R.normalized
  extension := R.extension

/-- The index in the intertwining distribution belongs to the ambient group. -/
def pointValue {x : Key K} (p : B.Presentation x) (z : p.Word)
    (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.pointIndex (B.P x).group) : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport j
      BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
        (R.selfMap p z c).toLinearMap f

def PointALIR (x : Key K) : Prop :=
  R.Compatible x ∧ ∀ (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group),
    let s := p.component z + (B.P x).sArthur
    B.pointDistribution (B.P x) (B.packet x) s f = R.pointValue p z f ∧
      (B.S.Support (B.P x) s f →
        ∀ h, (D.E x s).Matches f h → B.pointProduct (D.E x s) h = R.pointValue p z f)

end Operators
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
