import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.CoTempered.ScalarReduction
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-! # Recovering the two summands of a maximal induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a h

/-- The duality is defined on direct summands. Conjugation by the comparison
isomorphism sends restricted full-group endomorphisms to endomorphisms
which again come from the full group. -/
def AubertModel.FullEndomorphisms {G : Type g} [Group G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ T) : Prop :=
  M.Q.IsStableUnderRetracts ∧
    ∀ f : σ.IntertwiningMap σ, ∃ k : ρ.IntertwiningMap ρ,
      dualMap M.D M.ι M.ι
        (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem
          M.temperedSmooth M.temperedMem f) =
        restrictHom M.Q M.restrict M.smooth M.mem M.smooth M.mem k

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

set_option maxHeartbeats 1000000 in
/-- Comparison on the whole inductions. The co-tempered induction has a
splitting indexed by the tempered constituents, as supplied by `DualSplits`.
No ordering or matching of the ranges is specified. -/
def InductionComparisons (s : B.Swap x) : Prop :=
  ∀ c : p.Class,
    ∃ (e : (B.group x).X ≃ₜ* (B.group s.original).X)
      (q : B.Presentation s.original) (d : (B.packet q.residual).Occ) (Nt : q.Counts),
      q.t = 1 ∧ PacketCoordinates.Normalized R q ∧ R.Realizes q Nt ∧
      (∃ lab : Nt.Summand ((B.packet q.residual).label d) → LocalGroup.Irr.{g,r} (B.group x),
        Nonempty (Summands (R.ind p c) (fun j => ((B.group x).model (lab j)).representation))) ∧
      ∃ M : AubertModel.{_,_,h} (R.ind p c) (R.selfMap p p.flipAll c)
          ((R.ind q ((B.packet q.residual).toSupport d)).comp e.toMonoidHom)
          (pullOperator e (R.selfMap q q.flipAll ((B.packet q.residual).toSupport d))),
        M.FullEndomorphisms ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise)

set_option maxHeartbeats 1400000 in
/-- Two distinct marked constituents exhaust the induction. This holds also
after identifying the point groups. The comparison on the whole inductions
then supplies the matched pairs in the scalar reduction. -/
def SummandPairStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N), p.t = 1 → B.Paired x →
    Function.Injective (B.packet x).pairing → R.Realizes p N →
    (∀ (c : p.Class) (b b' : N.Summand c.val), b ≠ b' →
      (∀ j : N.Summand c.val, j = b ∨ j = b') ∧
      ∃ P : TwoSummands (R.ind p c),
        (P.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
        (P.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap) ∧
    (PacketCoordinates.Normalized R p →
      ∀ {y : Key K} (e : (B.group y).X ≃ₜ* (B.group x).X)
        (d : (B.packet p.residual).Occ)
        (b b' : N.Summand ((B.packet p.residual).label d)), b ≠ b' →
        let c := (B.packet p.residual).toSupport d
        ∃ Q : TwoSummands ((R.ind p c).comp e.toMonoidHom),
          TemperedSplitting.{u,v,w,i,g,r,o,a,i} R (x := y) (y := x) e p d Q ∧
          (Q.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
          (Q.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap) ∧
    ((B.packet x).MultiplicityFree → ∀ s : B.Swap x,
      B.Paired s.original → Function.Injective (B.packet s.original).pairing →
      InductionComparisons.{u,v,w,i,g,r,o,a,h} R p s →
      PairedInductions.{u,v,w,i,g,r,o,a,h,i} R p N S s)

end Langlands.Endoscopy.CoTempered
