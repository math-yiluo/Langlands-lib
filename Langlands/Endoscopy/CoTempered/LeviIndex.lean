import Langlands.Endoscopy.CoTempered.LeviEndpoint
import Langlands.Endoscopy.Generic.TableInduction

/-! # Change of representative and component indices for a paired Levi trace -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis MeasureTheory BaseChange
open scoped Classical
universe u v w i g r o a

namespace LeviIndex
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    (F : R.LeviFactors p) (w : p.Weyl) (s : A (B.P p.residual).I)
    (ε : (B.group p.residual).X)

/-- The original paired extension, with the subgroup index of the residual group. -/
def pointTrace (φ : SchwartzBruhat (R.linear.Levi p)) : ℂ :=
  letI := F.countGL
  letI := F.countRes
  (↑(B.pointIndex (B.P p.residual).group) : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution ((R.linear.glGroup p).haar.prod (B.group p.residual).haar)
        (R.linear.inducing p c) (R.inducing_admissible p c)
        (R.extension p w ((B.P p.residual).family.centralRelations.mkQ s) c).toLinearMap φ

/-- The action of the inverse lift moves the residual multiplier through
the extension before the source test is translated. -/
def original (R : D.Operators) {x : Key K} {p : B.Presentation x} (w : p.Weyl)
    (ε : (B.group p.residual).X) :
    SchwartzBruhat (R.linear.Levi p) ≃ₗ[ℂ] SchwartzBruhat (R.linear.Levi p) :=
  Hecke.TestFunction.leftTranslate ((R.lift p w).act.symm (1, ε))

def pointStable (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) : Distribution (B.Y.group P.group).X :=
  ((↑(B.pointIndex P.group) : ℂ)⁻¹) • ∑ j : L.Occ,
    L.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur)) •
      (B.Y.group P.group).theta (L.label j)

variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (t : A (B.P y).I)

def ratio : ℂ :=
  B.tensorRatio (B.P y).group (D.E y t).split.pos.param.group (D.E y t).split.neg.param.group

/-- Support on the two identity components, with an unrestricted first factor. -/
def Supported (H : LocalGroup.{g}) (k : SchwartzBruhat (H.X × LeviCycles.Pair D y t)) : Prop :=
  ∀ z ∈ Function.support k, z.2.1 ∈ (B.Y.group (D.E y t).split.pos.param.group).identity ∧
    z.2.2 ∈ (B.Y.group (D.E y t).split.neg.param.group).identity

def pointTarget (H : LocalGroup.{g}) (S : Distribution H.X) :
    Distribution (H.X × LeviCycles.Pair D y t) :=
  Distribution.tensor S (Distribution.tensor
    (pointStable B _ (D.E y t).posPacket) (pointStable B _ (D.E y t).negPacket))

def rowTarget (H : LocalGroup.{g}) (S : Distribution H.X) :
    Distribution (H.X × LeviCycles.Pair D y t) :=
  Distribution.tensor S (Distribution.tensor
    (Generic.tableStable B _ (D.E y t).posPacket) (Generic.tableStable B _ (D.E y t).negPacket))

end LeviIndex

open LeviIndex

set_option maxHeartbeats 2000000 in
/-- Transport a full matching identity between subgroup indices and row
indices, allowing a changed representative and arbitrary target tests.
Specialize to the sums used in the ordered Levi comparison. -/
def LeviIndexStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}, B.TrivialEndpoint →
    ∀ {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {x : Key K}
      {p : B.Presentation x} (F : R.LeviFactors p) (w : p.Weyl)
      (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)
      (H : LocalGroup.{g}) (S : Distribution H.X)
      (M : SchwartzBruhat (R.linear.Levi p) →
        SchwartzBruhat (H.X × LeviCycles.Pair D p.residual s) → Prop),
      let N := fun φ (k : SchwartzBruhat (H.X × LeviCycles.Pair D p.residual s)) =>
        M (original R w ε φ) (ratio D p.residual s • k)
      let law := ∀ φ k, Supported D p.residual s H k → M φ k →
        pointTrace F w s φ = pointTarget D p.residual s H S k
      (∀ φ, pointTrace F w s (original R w ε φ) =
        B.correction (B.P p.residual).group * LeviProduct.pairedTrace F w s ε φ) ∧
      (law ↔ ∀ φ k, Supported D p.residual s H k → N φ k →
        LeviProduct.pairedTrace F w s ε φ = rowTarget D p.residual s H S k) ∧
      (law → ∀ φ g (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
        N φ (SchwartzBruhat.tensor g (LeviCycles.sumTest D p.residual s k)) →
        LeviProduct.pairedTrace F w s ε φ = S g * ∑ j, (D.E p.residual s).value (k j))

end Langlands.Endoscopy.CoTempered
