import Langlands.Endoscopy.Classification.OrderedImage
import Langlands.Endoscopy.Generic.TableInduction

/-! # Residual transfer on the ordered packet rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open scoped Classical
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a

namespace OrderedResidual
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

def transport (B : PacketTable.{u,v,w,i,g,r,o} K) {G H G' H' : B.C.G}
    (e : G = G') (d : H = H') :
    SchwartzBruhat ((B.Y.group G).X × (B.Y.group H).X) ≃ₗ[ℂ]
      SchwartzBruhat ((B.Y.group G').X × (B.Y.group H').X) := by
  subst G' H'
  exact LinearEquiv.refl _ _

abbrev splitPoints (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :=
  (B.Y.group (D.E x s).split.pos.param.group).X × (B.Y.group (D.E x s).split.neg.param.group).X

/-- Transport the ordered product from the split parameters to their table keys. -/
abbrev toKeys (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :
    SchwartzBruhat (splitPoints D x s) ≃ₗ[ℂ] OrderedCuts.ProductTest D x s :=
  transport B (congrArg ECR.Parameter.group (D.choice x s).pos.eq.symm)
    (congrArg ECR.Parameter.group (D.choice x s).neg.eq.symm)

def Connected (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)
    (k : SchwartzBruhat (splitPoints D x s)) : Prop :=
  ∀ z ∈ Function.support k, z.1 ∈ (B.Y.group (D.E x s).split.pos.param.group).identity ∧
    z.2 ∈ (B.Y.group (D.E x s).split.neg.param.group).identity

variable (Y : D.OrderedCuts x s)

/-- The source orbit representatives lie on the specified component.
Matching and smooth transfer concern full functions on the connected product. -/
structure Geometry : Prop where
  points : B.C.kind (B.P x).group = .evenO →
    ∀ δ j, B.S.component (B.P x).group ((Y.groupOrbits.source δ).term j).x = (B.P x).family.det s
  realizes : ∀ f, B.S.Support (B.P x) s f → ∀ k, Connected D x s k →
    ((D.E x s).transfer.matching _ _ _ (D.E x s).xi f k ↔
      Y.groupOrbits.Matches f (toKeys D x s k))
  smooth : ∀ f, B.S.Support (B.P x) s f → ∃ k, Connected D x s k ∧
    (D.E x s).transfer.matching _ _ _ (D.E x s).xi f k
  grid : Y.GridSpan

def source (δ : Y.groupOrbits.Regular) : Distribution (B.group x).X :=
  (B.group x).orbital (Y.groupOrbits.source δ)

def target (δ : Y.groupOrbits.Regular) : Distribution (splitPoints D x s) :=
  (Y.groupOrbits.target δ).comp (toKeys D x s).toLinearMap

/-- The residual orbital distributions are fixed before any GL blocks are attached. -/
structure Result : Prop where
  component : B.C.kind (B.P x).group = .evenO →
    ∀ δ h k, (∀ z, B.S.component (B.P x).group z = (B.P x).family.det s →
      (h : SchwartzBruhat (B.group x).X) z = (k : SchwartzBruhat (B.group x).X) z) →
      source Y δ h = source Y δ k
  transfer : ∀ h, B.S.Support (B.P x) s h → ∃ (n : ℕ) (k : Fin n → (D.E x s).Tests),
    ECR.Parabolic.MatchesSum (D.E x s) h k ∧
    (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet x) (D.E x s) n) ∧
    ∀ δ, source Y δ h = target Y δ (∑ j, SchwartzBruhat.tensor (k j).1.val (k j).2.val)

end OrderedResidual

set_option maxHeartbeats 1600000 in
/-- Extend ECR2 to matching product tests and obtain the residual comparison
on those very orbits for the signed Levi calculation. -/
def OrderedResidualStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s),
    OrderedResidual.Geometry Y → ECR.ECR2Statement (B.packet x) (D.E x s) →
    Generic.ProductECR B (B.packet x) (D.E x s) ∧ OrderedResidual.Result Y

end Langlands.Endoscopy.CoTempered
