import Langlands.Endoscopy.MW.EllipticFiniteness

/-! # Elliptic extension of an elliptic twisted Levi datum -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u

/-- The Levi centralizer condition in the common dual coordinates. -/
def DualSubgroup.IsJointLevi {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
    (M : DualSubgroup L) : Prop :=
  M.model.dual = L.dual ⊓ Subgroup.centralizer
    (connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1)

/-- MW I.3.3 (3), existence of an elliptic extension. After the common
normalization, the joint translations of each Weil-fixed translate suffice. -/
def EllipticExtensionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (M : DualSubgroup L), L.toMatrixLGroup.Algebraic →
    M.model.toMatrixLGroup.IsReductiveModel → M.IsJointLevi →
    (∃ n : ℕ, 0 < n ∧ L.twist ^ n ∈ M.model.dual) →
    ∀ (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
    ∀ D : EndoscopicDatum M.model a, D.IsElliptic →
      ∃ z ∈ center M.model.toMatrixLGroup, ∀ w ∈ M.fixedCenter,
        ∃ v ∈ M.jointCenter, ∃ E : EndoscopicDatum L a,
          E.s = v * w * z * D.s ∧ E.cocycle = a ∧
          (E.group : Set _) = dualProduct L E.s D.group ∧ E.IsElliptic

end Langlands.Endoscopy.MW
