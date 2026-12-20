import Langlands.Endoscopy.Classification.LocalAubertStatement
import Langlands.Endoscopy.Classification.LocalFactors
import Langlands.Endoscopy.Classification.LocalIndexStatement
import Langlands.Endoscopy.Classification.LocalBoundary

/-! # The co-tempered character relations with subgroup indices -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet

universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W)

/-- Keep the table, presentations and operators and change the normalization of matching. -/
def row : LocalSystem.{u,v,w,i,g,r,o,a} W where
  table := L.table
  presents := L.presents
  transfer K := (L.transfer K).row
  ops K := (L.ops K).row

def PointCharacter (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let D := L.transfer G.extension
  let x := G.key ψ
  (L.table G.extension).Paired x ∧ D.PointECR1 x ∧ D.PointECR2 x

def PointRelations (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  L.PointCharacter G ψ ∧ (L.ops G.extension).PointALIR (G.key ψ)

def PointPacketInput (G : Index (Quadratic W)) : Prop :=
  (∀ ψ, G.Tempered ψ → L.PointRelations G ψ) ∧
  ∀ H : Index (Quadratic W), H.degree < G.degree → ∀ ψ, L.PointRelations H ψ

def PointTemperedInput (G : Index (Quadratic W)) : Prop :=
  ∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    L.PointCharacter H φ ∧ (L.table H.extension).TemperedSubset (H.key φ)

/-- What remains of the tempered input in the presence of the packet input. -/
def Supplement (G : Index (Quadratic W)) : Prop :=
  (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    (L.table H.extension).TemperedSubset (H.key φ)) ∧
  ∀ H : Index (Quadratic W), H.degree = G.degree → H ≠ G → ∀ φ, H.Tempered φ →
    L.PointCharacter H φ

/-- Conversion of the two induction hypotheses and the source of the supplement
in simultaneous induction at the current degree. -/
def PointRanges (G : Index (Quadratic W)) : Prop :=
  (L.row.PacketInput G ↔ L.PointPacketInput G) ∧
  (L.row.TemperedInput G ↔ L.PointTemperedInput G) ∧
  (L.PointPacketInput G → (L.PointTemperedInput G ↔ L.Supplement G)) ∧
  ∀ C : Comparisons W,
    ((L.row.claims C).Hypothesis1104 G ↔ L.PointPacketInput G) ∧
    ((L.row.claims C).Hypothesis511 G ↔ L.PointTemperedInput G) ∧
    ((L.row.claims C).Below G → L.row.Early C G → L.PointPacketInput G ∧ L.Supplement G)

end LocalSystem

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- Virtual sum with the index of the subgroup of points. -/
def AubertRow.pointSum {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow R x) (J : B.Duality) (s : A (B.P x).I) (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.pointIndex (B.P x).group) : ℂ)⁻¹ *
    ∑ j, X.swap.old.pairing j ((B.P x).family.centralRelations.mkQ s) *
      J.virtual (B.P x) s (X.swap.old.label j) f

namespace AubertFamily
variable {n : ℕ} (U : AubertFamily.{u,v,w,i,g,r,o,l} B n)
    (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ)

def PointPrincipal (T : Twisted D x) : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t → T f = (U.source x h c).pointSum U.J 0 t.val

/-- Evaluate at the chosen twisted key after identifying its parameter with the factor. -/
def pointSideSum {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (a : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (t : B.S.ConnectedTest d.factor.param.group) : ℂ :=
  (U.source d.key a.1 a.2).pointSum U.J 0
    ((show d.factor.param.group = (B.P d.key).group from congrArg ECR.Parameter.group d.eq.symm) ▸ t.val)

def PointEndoscopic (closed : Closed (n := n) D x) : Prop := ∀ s f, B.S.Support (B.P x) s f →
  ∀ t, (D.E x s).Matches f t → (U.source x h c).pointSum U.J s f =
    U.pointSideSum (D.choice x s).pos (closed s).1 t.1 *
    U.pointSideSum (D.choice x s).neg (closed s).2 t.2

end AubertFamily
end PacketTable

open PacketTable.AubertFamily

/-- Factor closure, conversion of the virtual transfers, and the character conclusion
for the common assignment in the two normalizations. -/
def LocalAubertRangeStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W),
    (∀ K, (L.table K).TrivialEndpoint) → ∀ G : Index (Quadratic W),
    L.PointRanges G ∧
    ∀ (ψ : G.Param) (c : G.CoTempered ψ),
      let B := L.table G.extension
      let D := L.transfer G.extension
      let x := G.key ψ
      B.DeligneTwist → ∃ closed : Closed (n := G.degree) D x,
      ∀ (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree) (T : Twisted D x),
        U.Virtual →
        (U.PointPrincipal D x le_rfl c T ↔ U.Principal D.row x le_rfl c T) ∧
        (U.PointEndoscopic D x le_rfl c closed ↔ U.Endoscopic D.row x le_rfl c closed) ∧
        (L.PointTemperedInput G → U.Assigned → U.Star →
          U.PointPrincipal D x le_rfl c T → U.Normalized D x T → U.PointEndoscopic D x le_rfl c closed →
          (U.source x le_rfl c).Prescribed U.J ∧ L.row.Character G ψ ∧
          L.PointCharacter G ψ ∧ (B.packet x).MultiplicityFree ∧
          ∀ s f, B.S.Support (B.P x) s f → ∀ t t', (D.E x s).Matches f t →
            (D.E x s).Matches f t' → B.pointProduct (D.E x s) t = B.pointProduct (D.E x s) t')

end Langlands.Endoscopy.Classification
