import Langlands.Endoscopy.CoTempered.DualSplitting
import Langlands.Endoscopy.CoTempered.SummandPair
import Langlands.Endoscopy.Classification.LocalIndependence

/-! # A common tempered presentation for the splitting and the reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l h t

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {m : ℕ} (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B m)
    {x : Key K} (hx : x.G.degree ≤ m) (c : x.G.CoTempered x.ψ) (p : B.Presentation x)

theorem residualBound : p.residual.G.degree ≤ x.G.degree :=
  (Nat.le_add_right _ _).trans (le_of_eq p.balance.symm)

/-- The original induction and its identification under duality, for one
presentation and all splittings of its tempered counterpart. -/
structure SwapGeometry where
  co : p.residual.G.CoTempered p.residual.ψ
  q : B.Presentation (U.source x hx c).swap.original
  count : q.t = p.t
  same : q.residual = (U.source p.residual ((residualBound p).trans hx) co).swap.original
  aligned : Aligned (U.source x hx c) p
    (U.source p.residual ((residualBound p).trans hx) co) q same
  images :
    let X := U.source x hx c
    let Y := U.source p.residual ((residualBound p).trans hx) co
    ∀ e₀, AssignedBy Y U.J e₀ → ∀ Nt, R.Realizes q Nt →
      ∀ St : R.Splitting q Nt, InductionImages X U.J p Y q R same e₀ Nt St

namespace SwapGeometry
variable {R U hx c p} (Z : SwapGeometry R U hx c p)

/-- Identify the co-tempered inducing class through the residual packet. -/
abbrev inducing (e₀ : (U.source p.residual ((residualBound p).trans hx) Z.co).swap.old.Occ ≃
    (B.packet p.residual).Occ) (d : (B.packet Z.q.residual).Occ) : p.Class :=
  (B.packet p.residual).toSupport (e₀ (residualEquiv (U.source x hx c) p
    (U.source p.residual ((residualBound p).trans hx) Z.co) Z.q Z.same d))

set_option maxHeartbeats 1200000 in
/-- Only the comparison on the entire induction for each original occurrence
is needed. There are no chosen summands or eigenvalues in this condition. -/
def Reflection : Prop :=
  let X := U.source x hx c
  let Y := U.source p.residual ((residualBound p).trans hx) Z.co
  PacketCoordinates.Normalized R Z.q ∧
  ∀ e₀, AssignedBy Y U.J e₀ → ∀ d : (B.packet Z.q.residual).Occ,
    let z := Z.inducing e₀ d
    let b := (B.packet Z.q.residual).toSupport d
    ∃ (e : (B.group x).X ≃ₜ* (B.group X.swap.original).X)
      (M : AubertModel.{g,max g r,h} (R.ind p z) (R.selfMap p p.flipAll z)
        ((R.ind Z.q b).comp e.toMonoidHom) (pullOperator e (R.selfMap Z.q Z.q.flipAll b))),
      M.FullEndomorphisms ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise)

end SwapGeometry

set_option maxHeartbeats 1600000 in
/-- The same images give the packet splitting at every rank and supply the
comparison on a maximal stage, for the given realized counting data. -/
def SwapGeometryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G → L.TemperedInput G →
    (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    ∀ {K : Option (Quadratic W)} (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l}
      (L.table K) G.degree), U.Assigned →
    ∀ (x : Key K) (hx : x.G.degree ≤ G.degree) (c : x.G.CoTempered x.ψ),
      (x.G = G ∨ x.G.degree < G.degree) →
      let R := L.ops K
      let X := U.source x hx c
      ((L.table K).packet x).MultiplicityFree ∧
      ((∀ p, Nonempty (SwapGeometry R U hx c p)) → DualInduction X U.J R) ∧
      ∀ (p : (L.table K).Presentation x) (N : p.Counts) (S : R.Splitting p N),
        p.t = 1 → R.Realizes p N → ∀ Z : SwapGeometry R U hx c p,
        SwapGeometry.Reflection.{u,v,w,i,g,r,o,a,l,h} Z → HasStarTests.{t,g,r,i,o,u,v,w,a} R p N →
        DiagramStages.{u,v,w,i,g,r,o,a,l,h,i,t} R G U p N S

end Langlands.Endoscopy.CoTempered
