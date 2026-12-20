import Langlands.Endoscopy.CoTempered.AubertPairs
import Langlands.Endoscopy.CoTempered.AubertRestriction
import Langlands.Endoscopy.CoTempered.LocalTower
import Langlands.Endoscopy.CoTempered.StarSummand

/-! # The co-tempered scalar relation from local diagram and induction data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l h f t k n m

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)

/-- A finite group acting by the paired normalized operators of one presentation. -/
def FiniteAction : Prop :=
  ∃ (H : Type f) (_ : Group H) (_ : Finite H) (word : p.Word → H),
    ∀ c : p.Class, ∃ A : H →* Module.End ℂ _,
      ∀ z, (R.selfMap p z c).toLinearMap = A (word z)

/-- The tempered pair in a realized splitting, with the finite action used
to recover the scalar relation from the distributional relation. -/
def TemperedSplitting {y : Key K} (e : (B.group x).X ≃ₜ* (B.group y).X) (q : B.Presentation y)
    (d : (B.packet q.residual).Occ)
    (Q : TwoSummands ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)) : Prop :=
  q.t = 1 ∧ FiniteAction.{u,v,w,i,g,r,o,a,f} R q ∧
    ∃ (Nt : q.Counts) (St : R.Splitting q Nt)
      (indices : Bool → Nt.Summand ((B.packet q.residual).label d)),
      R.Realizes q Nt ∧ indices false ≠ indices true ∧
      ∀ j, (Q.part j).toSubmodule = LinearMap.range
        ((St ((B.packet q.residual).toSupport d)).inc (indices j)).toLinearMap

/-- Comparison of the actual inductions attached to a fixed swap, prior to
computing the eigenvalues of the tempered operator. -/
def PairedInductions (s : B.Swap x) : Prop :=
  ∀ (c : p.Class) (b b' : N.Summand c.val), b ≠ b' →
    ∃ P : TwoSummands (R.ind p c),
      (P.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
      (P.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap ∧
      ∃ (e : (B.group x).X ≃ₜ* (B.group s.original).X)
        (q : B.Presentation s.original) (d : (B.packet q.residual).Occ)
        (Q : TwoSummands ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)),
        TemperedSplitting.{u,v,w,i,g,r,o,a,f} R (x := x) (y := s.original) e q d Q ∧
        ∃ M : AubertModel.{_,_,h} (R.ind p c) (R.selfMap p p.flipAll c)
          ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)
          (pullOperator e (R.selfMap q q.flipAll ((B.packet q.residual).toSupport d))),
          Nonempty (M.Matched P Q) ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise)

/-- The geometric and diagram inputs at each one-block stage, indexed by
the same family of Aubert rows as the top packet. -/
def DiagramStages (G : Index (Quadratic W)) (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l}
    B G.degree) : MaximalTests R :=
  fun {y} q M T =>
    (y.G = G ∨ y.G.degree < G.degree) ∧
    ∃ (h : y.G.degree ≤ G.degree) (c : y.G.CoTempered y.ψ),
      let X := U.source y h c
      B.Independent X.swap.original ∧
      PairedInductions.{u,v,w,i,g,r,o,a,h,f} R q M T X.swap ∧
      HasStarTests.{t,g,r,i,o,u,v,w,a} R q M

/-- The scalar part of the co-tempered argument on a fixed local system,
conditional on the realization of the packets, towers and diagrams. -/
def ScalarReductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (c : G.CoTempered ψ),
    let B := L.table G.extension
    let R := L.ops G.extension
    let x := G.key ψ
    ∀ U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree,
      L.PacketInput G → L.TemperedInput G →
      (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
        (L.table H.extension).PairingBijection (H.key φ)) →
      U.Assigned → DualInduction (U.source x le_rfl c) U.J R →
      (∀ (p : B.Presentation x) (N : p.Counts), R.Realizes p N → ∀ S : R.Splitting p N,
        HasTower.{u,v,w,i,g,r,o,a,k,n,m} R p N S
          (DiagramStages.{u,v,w,i,g,r,o,a,l,h,f,t} R G U)) → R.Scalar x

end Langlands.Endoscopy.CoTempered
