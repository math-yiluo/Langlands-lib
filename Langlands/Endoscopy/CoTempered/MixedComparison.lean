import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # The comparison data of AGIKMS Lemma 4.4.4 from Aubert duality and transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a

namespace MixedComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
  {y x : Key K}

/-- The commutation clause of `MixedPairing.Comparison D y x` for prescribed data: every
supported test at `x` on the component `move s` is a finite sum of supported tests with
pure matching pairs, and the signed transform of the packet of `y` at `s` is the sum of
the products of the transformed factor packets. -/
def Commutes (move : A (B.P y).I ≃+ A (B.P x).I)
    (dual : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group) (sign : B.S.Irr (B.P y).group → ℂ)
    (pos : ∀ s, MixedPairing.Factor (D.E y s).posPacket (D.E x (move s)).posPacket)
    (neg : ∀ s, MixedPairing.Factor (D.E y s).negPacket (D.E x (move s)).negPacket) : Prop :=
  ∀ s f, B.S.Support (B.P x) (move s) f →
    ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P x).group) (h : Fin n → (D.E x (move s)).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
      (∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (D.E x (move s)).Matches (t j) (h j)) ∧
      (↑(B.C.kind (B.P y).group).index : ℂ)⁻¹ * B.S.weightedValue (B.packet y)
        (MixedPairing.image dual sign) ((B.P y).family.centralRelations.mkQ (s + (B.P y).sArthur)) f =
        ∑ j, MixedPairing.transformed (Q := (D.E x (move s)).split.pos.param)
          (D.E y s).posPacket (pos s).dual (pos s).sign (h j).1 *
          MixedPairing.transformed (Q := (D.E x (move s)).split.neg.param)
          (D.E y s).negPacket (neg s).dual (neg s).sign (h j).2

variable {D}

/-- The comparison with the prescribed fields. -/
def comparison (hg : (B.P x).group = (B.P y).group) (move : A (B.P y).I ≃+ A (B.P x).I)
    (det : ∀ s, (B.P x).family.det (move s) = (B.P y).family.det s)
    (dual : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group) (sign : B.S.Irr (B.P y).group → ℂ)
    (sign_sq : ∀ π, sign π ^ 2 = 1)
    (twists : B.C.kind (B.P x).group = .evenO →
      B.S.TwistComparison (B.packet y) (B.packet x) (MixedPairing.image dual sign))
    (pos : ∀ s, MixedPairing.Factor (D.E y s).posPacket (D.E x (move s)).posPacket)
    (neg : ∀ s, MixedPairing.Factor (D.E y s).negPacket (D.E x (move s)).negPacket)
    (commute : Commutes D move dual sign pos neg) : MixedPairing.Comparison D y x where
  move := move
  det := det
  kind := (congrArg B.C.kind hg).symm
  dual := dual
  sign := sign
  sign_sq := sign_sq
  twists := twists
  pos := pos
  neg := neg
  commute := commute

end MixedComparison

/-- AGIKMS Lemma 4.4.4, the data used in its proof for the pair `(y, x)`, where `x`
is the Aubert dual of `y`. The Aubert duality `J` on the common group of the two keys
is given on every component by `π ↦ β(π) π̂`; it commutes with endoscopic transfer at
`y` on every component; ECR2 holds at `y`; every supported test at `x` is a sum of
tests with pure matching pairs; supported matching pairs at `(x, move s)` are matching
pairs at `(y, s)` on the same tests; the factor groups at `(x, move s)` are those at
`(y, s)`, and the two families of factor comparisons use the duality and the signs of
`J`; and for a full even orthogonal group the determinant
twists act on both packets, commuting with the duality and preserving its signs.
Then the twist comparison and the commutation clause of `MixedPairing.Comparison D y x`
hold for the prescribed duality, signs and factor comparisons, so that
`MixedComparison.comparison` gives the comparison. -/
def MixedComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (J : B.Duality) (y x : Key K) (hg : (B.P x).group = (B.P y).group)
    (move : A (B.P y).I ≃+ A (B.P x).I)
    (dual : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group),
    (∀ π, HEq (dual π) (J.dual _ π)) →
    (B.C.kind (B.P x).group = .evenO →
      B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
        Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
        (∀ π, dual (t.twist π) = t'.twist (dual π)) ∧
        ∀ π, J.sign _ (t.twist π) = J.sign _ π) →
    ∀ (pos : ∀ s, MixedPairing.Factor (D.E y s).posPacket (D.E x (move s)).posPacket)
      (neg : ∀ s, MixedPairing.Factor (D.E y s).negPacket (D.E x (move s)).negPacket),
    (∀ s, (D.E x (move s)).split.pos.param.group = (D.E y s).split.pos.param.group) →
    (∀ s, (D.E x (move s)).split.neg.param.group = (D.E y s).split.neg.param.group) →
    (∀ s π, HEq ((pos s).dual π) (J.dual _ π)) → (∀ s, (pos s).sign = J.sign _) →
    (∀ s π, HEq ((neg s).dual π) (J.dual _ π)) → (∀ s, (neg s).sign = J.sign _) →
    (∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
      ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P x).group) (h : Fin n → (D.E x (move s)).Tests),
        (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
        ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (D.E x (move s)).Matches (t j) (h j)) →
    (∀ s (f : B.S.Test (B.P x).group) (h : (D.E x (move s)).Tests),
      B.S.Support (B.P x) (move s) f → (D.E x (move s)).Matches f h →
        B.S.Support (B.P y) s (hg ▸ f) ∧
        ∃ h' : (D.E y s).Tests, (D.E y s).Matches (hg ▸ f) h' ∧
          HEq h'.1 h.1 ∧ HEq h'.2 h.2) →
    (∀ s, D.EndoscopicAubert y J s) → D.ECR2 y →
    (∀ s π f, B.S.Support (B.P y) s f →
      J.virtual (B.P y) s π f = J.sign _ π * B.S.theta _ (J.dual _ π) f) →
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).pos.key).group),
      J.virtual (B.P (D.choice y s).pos.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).neg.key).group),
      J.virtual (B.P (D.choice y s).neg.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
    (B.C.kind (B.P x).group = .evenO →
      Nonempty (B.S.TwistComparison (B.packet y) (B.packet x)
        (MixedPairing.image dual (J.sign _)))) ∧
    MixedComparison.Commutes D move dual (J.sign _) pos neg

end Langlands.Endoscopy.CoTempered
