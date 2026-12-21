import Langlands.Endoscopy.Classification.MultiplicativeActionProof

/-! # Constructing component labels on the summands of a distinguished induction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

/-- Laws of the inducing data and elementary operators. Only the residual packet's
pairing enters the extension formula. -/
structure Laws : Prop where
  unit : ∀ c, R.NormalizedUnit p c
  translates : ∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes
  multiply : ∀ c, R.ExtensionMultiplicative p c
  residual : ∀ (d : (B.packet p.residual).Occ) b v,
    (R.extension p 1 b ((B.packet p.residual).toSupport d)).toLinearEquiv v =
      (B.packet p.residual).pairing d b • v
  permutation : ∀ c σ, R.pairedOp p c (p.permGen σ) = 1
  bad : ∀ c j, ¬ B.C.goodType (B.P x).group (p.gl j) → R.pairedOp p c (p.reflGen j) = 1
  repeated : ∀ c j, B.C.goodType (B.P x).group (p.gl j) → ∀ k : (B.P p.residual).I,
    p.gl j = (B.P p.residual).block k → R.pairedOp p c (p.reflGen j) =
      R.pairedOp p c (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)))

/-- The label at each occurrence is an eigencharacter for every embedding of
its model. Its restriction is the character of the inducing occurrence. -/
def Labels (N : p.Counts) (ℓ : (B.packet x).Occ → AddChar (B.P x).family.Full ℂ) : Prop :=
  ∀ j : N.Occ,
    let c := (B.packet p.residual).toSupport j.1
    (∀ b, ℓ (N.matchOcc j) (p.blockInclusion.inclusion b) = (B.packet p.residual).pairing j.1 b) ∧
    ∀ n : p.Normalizer,
      ∀ ι : ((B.group x).model (N.label c.val j.2)).representation.IntertwiningMap (R.ind p c),
        ∀ y, R.pairedOp p c n (ι y) = ℓ (N.matchOcc j) (p.componentHom n).toAdd • ι y

end InducedLabels

/-- A multiplicity-free splitting of each induction determines a unique labeling
of its marked constituents, without prescribing the target pairing. -/
def InducedLabelsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts),
    N.MultiplicityFree → R.Splitting p N → InducedLabels.Laws R p →
    ∃! ℓ, InducedLabels.Labels R p N ℓ

end Langlands.Endoscopy.Tempered
