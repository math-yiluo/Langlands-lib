import Langlands.Endoscopy.CoTempered.MixedComparison
import Langlands.Endoscopy.CoTempered.MixedFactorComparison
import Langlands.Endoscopy.Classification.LocalAubertNegative

/-! # The mixed comparison of AGIKMS Lemma 4.4.4 from its inputs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a l

/-- AGIKMS Lemma 4.4.4 for the pair `(y, x)`, where `x` is the Aubert dual of `y`: the
data of `MixedComparison.comparison` beyond the identification `move`, the duality `dual`
and the signs `J.sign`. There are positive factor comparisons with the dualities `pdual s`,
the signs of `J` and the scalars `β s`, obtained as in Lemma 4.4.4 (1)
(`MixedFactorComparisonStatement`). For a full even orthogonal group there is the twist
comparison. The commutation clause holds with these positive factors and the
co-tempered negative factors `(N s).factor`. The remaining hypotheses are those of
`MixedComparisonStatement` that concern the ambient pair. -/
def MixedComparisonAssemblyStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (R : InfinitesimalData.{u,v,w,l} B.C) (J : B.Duality) (y x : Key K)
    (hg : (B.P x).group = (B.P y).group) (move : A (B.P y).I ≃+ A (B.P x).I)
    (dual : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group),
    (∀ π, HEq (dual π) (J.dual _ π)) →
    (B.C.kind (B.P x).group = .evenO →
      B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
        Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
        (∀ π, dual (t.twist π) = t'.twist (dual π)) ∧
        ∀ π, J.sign _ (t.twist π) = J.sign _ π) →
    ∀ (hp : ∀ s, (D.E x (move s)).split.pos.param.group = (D.E y s).split.pos.param.group)
      (pdual : ∀ s, B.S.Irr (D.E y s).split.pos.param.group ≃
        B.S.Irr (D.E x (move s)).split.pos.param.group)
      (β : A (B.P y).I → ℂ)
      (T : ∀ s, PacketTable.AubertFamily.Twisted D (D.choice y s).pos.key),
    (∀ s π, HEq (pdual s π) (J.dual _ π)) →
    (∀ s π, J.sign (D.E y s).split.pos.param.group π ^ 2 = 1) → (∀ s, β s ^ 2 = 1) →
    (∀ s, D.ECR1 (D.choice y s).pos.key) → (∀ s, D.ECR1 (D.choice x (move s)).pos.key) →
    (∀ s, D.PrincipalAubert (D.choice y s).pos.key J
      (D.L (D.choice y s).pos.key).extendedTheta (T s)) →
    (∀ s (t : B.S.ConnectedTest (D.choice x (move s)).pos.factor.param.group), ∃ f,
      (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f
        ((D.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))) →
    (∀ s f (t : B.S.ConnectedTest (D.choice x (move s)).pos.factor.param.group),
      (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f
        ((D.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t)) →
      ∃ f', (D.L (D.choice x (move s)).pos.key).matching
          (D.L (D.choice x (move s)).pos.key).principal f'
          ((D.choice x (move s)).pos.atKey rfl t) ∧
        T s f = β s * (D.L (D.choice x (move s)).pos.key).extendedTheta f') →
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).pos.key).group),
      J.virtual (B.P (D.choice y s).pos.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
    ∀ N : ∀ s, PacketTable.Transfers.Negative D R J y x s (move s),
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).neg.key).group),
      J.virtual (B.P (D.choice y s).neg.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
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
    ∃ pos : ∀ s, MixedPairing.Factor (D.E y s).posPacket (D.E x (move s)).posPacket,
      (∀ s, (pos s).dual = pdual s ∧ (pos s).sign = J.sign _ ∧ (pos s).beta = β s) ∧
      (B.C.kind (B.P x).group = .evenO →
        Nonempty (B.S.TwistComparison (B.packet y) (B.packet x)
          (MixedPairing.image dual (J.sign _)))) ∧
      MixedComparison.Commutes D move dual (J.sign _) pos (fun s => (N s).factor)

end Langlands.Endoscopy.CoTempered
