import Langlands.Endoscopy.Classification.LocalAubertRange

/-! # The two-dimensional Arthur representation for SO₃ -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index Langlands.Weil.Local PacketTable.AubertFamily
open scoped Classical

universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Shape of a degree two Arthur block or the empty side of its split. -/
def PlaneBlock (P : ECR.Parameter.{u,v,w,i} B.C) (n : ℕ) : Prop :=
  B.C.dimension P.blocks = n ∧ P.bad = 0 ∧ Fintype.card P.I = n / 2 ∧
  (∀ j, B.C.lDim (P.block j) = 1 ∧ B.C.arthurDim (P.block j) = 2) ∧
  P.sArthur = z P.I ∧ (∀ s : A P.I, s = 0 ∨ s = z P.I) ∧
  (∀ s, P.family.centralRelations.mkQ s = 0) ∧
  B.pointIndex P.group = if n = 0 then 1 else (B.C.kind P.group).index

/-- The sum of the individual characters without coefficients or index. -/
def rawTrace {P : ECR.Parameter.{u,v,w,i} B.C}
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (f : B.S.Test P.group) : ℂ :=
  ∑ j, B.S.theta P.group (π.label j) f

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W)

/-- At zero the entire parameter is on the positive side. At the nonzero
representative it is on the negative side. Each factor includes its twist. -/
def ArthurShape : Prop :=
  let x : Key (W := W) none := (oddSO 1).key (plane W true)
  let B := L.table none
  let D := L.transfer none
  B.PlaneBlock (B.P x) 2 ∧ B.pointIndex (B.P x).group = 1 ∧
    (∀ j s, B.sign x j s = 1) ∧
    ∀ s, let d := D.choice x s
         let p := if s = 0 then 2 else 0
         let m := if s = 0 then 0 else 2
         d.pos.key.G.degree = p ∧ d.neg.key.G.degree = m ∧
           B.PlaneBlock d.pos.factor.param p ∧ B.PlaneBlock d.neg.factor.param m

/-- The support restriction on the ambient full test is automatic for SO₃. -/
def ArthurTrace : Prop :=
  let x : Key (W := W) none := (oddSO 1).key (plane W true)
  let B := L.table none
  let D := L.transfer none
  (∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = B.rawTrace (B.packet x) h.val) ∧
    ∀ s f, let E := D.E x s
           ∀ t, E.Matches f t →
             B.rawTrace (B.packet x) f =
               ((↑(B.pointIndex E.split.pos.param.group) : ℂ)⁻¹ * B.rawTrace E.posPacket t.1.val) *
               ((↑(B.pointIndex E.split.neg.param.group) : ℂ)⁻¹ * B.rawTrace E.negPacket t.2.val)

/-- The swap and signs can be evaluated before the character comparison. -/
def ArthurSigns : Prop :=
  let x : Key (W := W) none := (oddSO 1).key (plane W true)
  let B := L.table none
  ∀ {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x) (J : B.Duality),
    X.swap.φ = plane W false ∧ R.beta (B.P x).blocks = -1 ∧
    (X.Star J ↔ ∀ j, J.sign _ (X.swap.old.label j) = -1)

/-- Specialization of the application with either the direct tempered input or
its source in the degree induction. -/
def ArthurApplication : Prop :=
  let G : Index (Quadratic W) := oddSO 1
  let x : Key (W := W) none := G.key (plane W true)
  let B := L.table none
  let D := L.transfer none
  B.DeligneTwist → ∃ (c : G.CoTempered (plane W true)) (closed : Closed (n := 2) D x),
    ∀ (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B 2) (T : Twisted D x),
      (L.PointTemperedInput G ∨ (L.PointPacketInput G ∧ L.Supplement G) ∨
        ∃ C : Comparisons W, (L.row.claims C).Below G ∧ L.row.Early C G) →
      U.Assigned → U.Star → U.Virtual → U.PointPrincipal D x le_rfl c T →
      U.Normalized D x T → U.PointEndoscopic D x le_rfl c closed →
        (U.source x le_rfl c).Prescribed U.J ∧ (B.packet x).MultiplicityFree ∧
        L.PointCharacter G (plane W true) ∧ L.ArthurTrace ∧
        ∀ f, (D.L x).extendedTheta f = -T f

end LocalSystem

/-- The non-tempered Arthur plane on the local Weil group, with both sides of every split. -/
def LocalArthurPlaneStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ¬ (oddSO 1).Tempered (plane W true) ∧ (oddSO 1).CoTempered (plane W true) ∧
    ∀ L : LocalSystem.{u,v,w,i,g,r,o,a} W, (∀ K, (L.table K).TrivialEndpoint) →
      L.ArthurShape ∧ L.ArthurSigns.{u,v,w,i,g,r,o,a,l} ∧
      (L.PointCharacter (oddSO 1) (plane W true) → L.ArthurTrace) ∧
      L.ArthurApplication.{u,v,w,i,g,r,o,a,l}

end Langlands.Endoscopy.Classification
