import Langlands.Endoscopy.Classification.LocalAubert

/-! # Finite combinations of matching tests at the exchanged tempered parameters -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
universe u v w i g r o a l t

/-- One common linear combination for all traces in a comparison. -/
structure MatchingSum {T : Type t} (valid : T → Prop) where
  count : ℕ
  test : Fin count → T
  coeff : Fin count → ℂ
  condition : ∀ k, valid (test k)

def MatchingSum.eval {T : Type t} {valid : T → Prop} (F : MatchingSum valid)
    (φ : T → ℂ) : ℂ := ∑ k, F.coeff k * φ (F.test k)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Connected tests in the coordinates of a key presenting the chosen factor. -/
def Side.atKey {M : Multiset B.C.Block} (d : B.Side x M) {y : Key K} (e : d.key = y)
    (f : B.S.ConnectedTest d.factor.param.group) : B.S.ConnectedTest (B.P y).group :=
  (congrArg ECR.Parameter.group (d.eq.symm.trans (congrArg B.P e))) ▸ f

namespace AubertRow
variable {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x)

/-- Trace at the old label on the old group. -/
def oldTrace (j : X.swap.old.Occ) (f : B.S.Test (B.P X.swap.original).group) : ℂ :=
  B.S.theta _ ((B.packet X.swap.original).label j) f

/-- Virtual trace at the same occurrence transported to the target group. -/
def virtualTrace (J : B.Duality) (j : X.swap.old.Occ) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) : ℂ := J.virtual (B.P x) s (X.swap.old.label j) f

end AubertRow

namespace Transfers
variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)

abbrev PrincipalTests :=
  {f : (D.L x).Coset → ℂ // (D.L x).test f} × B.S.ConnectedTest (B.P x).group

def PrincipalMatch (p : D.PrincipalTests x) : Prop := (D.L x).matching (D.L x).principal p.1 p.2

abbrev SplitTests (s : A (B.P x).I) := B.S.Test (B.P x).group × (D.E x s).Tests

def SplitMatch (s : A (B.P x).I) (p : D.SplitTests x s) : Prop :=
  B.S.Support (B.P x) s p.1 ∧ (D.E x s).Matches p.1 p.2

end Transfers

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ)

/-- The twisted and connected transposes use the same finite sum of old matching tests. -/
def PrincipalTranspose (T : Twisted D x) : Prop :=
  let X := U.source x h c
  ∀ f t, (D.L x).matching (D.L x).principal f t →
    ∃ F : MatchingSum (D.PrincipalMatch X.swap.original),
      T f = F.eval (fun p => (D.L X.swap.original).extendedTheta p.1) ∧
      ∀ j, X.virtualTrace U.J j 0 t.val = F.eval (fun p => X.oldTrace j p.2.val)

/-- Component representative and ordered factors of the original endoscopic datum. -/
structure Alignment (cl : Closed (n := n) D x) (s : A (B.P x).I) where
  rep : A (B.P (U.source x h c).swap.original).I
  quotient : (U.source x h c).swap.quotient ((B.P x).family.centralRelations.mkQ s) =
    (B.P (U.source x h c).swap.original).family.centralRelations.mkQ rep
  pos : (D.choice (U.source x h c).swap.original rep).pos.key =
    (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).swap.original
  neg : (D.choice (U.source x h c).swap.original rep).neg.key =
    (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).swap.original
  posTwist : (D.choice (U.source x h c).swap.original rep).pos.factor.eta = (D.choice x s).pos.factor.eta
  negTwist : (D.choice (U.source x h c).swap.original rep).neg.factor.eta = (D.choice x s).neg.factor.eta

/-- The full test and the tensor of connected tests are compared label by label
with the same finite combination. No pairing weights enter this condition. -/
def EndoscopicTranspose (cl : Closed (n := n) D x) : Prop :=
  let X := U.source x h c
  ∀ s, ∃ m : U.Alignment D x h c cl s,
    let d := D.choice x s
    let d₀ := D.choice X.swap.original m.rep
    let Y := U.source d.pos.key (cl s).1.1 (cl s).1.2
    let Z := U.source d.neg.key (cl s).2.1 (cl s).2.2
    ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
      ∃ F : MatchingSum (D.SplitMatch X.swap.original m.rep),
        (∀ j, X.virtualTrace U.J j s f = F.eval (fun p => X.oldTrace j p.1)) ∧
        ∀ j k, Y.virtualTrace U.J j 0 (d.pos.atKey rfl t.1).val *
            Z.virtualTrace U.J k 0 (d.neg.atKey rfl t.2).val =
          F.eval (fun p => Y.oldTrace j (d₀.pos.atKey m.pos p.2.1).val *
            Z.oldTrace k (d₀.neg.atKey m.neg p.2.2).val)

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
