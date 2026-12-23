import Langlands.Endoscopy.MW.DualProduct

/-! # Finiteness of the elliptic parameters in a twisted Levi family -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W} (M : DualSubgroup L)

/-- The part of the Weil-fixed Levi center fixed also by the twist. -/
def DualSubgroup.jointCenter : Subgroup (ComplexGL L.n) :=
  M.fixedCenter ⊓ Subgroup.centralizer {L.twist}

/-- Ambient central elements among the joint translations. -/
def DualSubgroup.denominator : Subgroup M.jointCenter :=
  (center L.toMatrixLGroup).subgroupOf M.jointCenter

variable [TopologicalSpace W] {a : W → ComplexGL L.n}

/-- The parameters of elliptic extensions formed with the connected dual
centralizer. The common translate `z` allows normalization of the cocycle. -/
def DualSubgroup.ellipticClasses (D : EndoscopicDatum M.model a) (z : ComplexGL L.n) :
    Set (M.jointCenter ⧸ M.denominator) :=
  {q | ∃ (x : M.jointCenter) (E : EndoscopicDatum L a),
    QuotientGroup.mk x = q ∧ E.s = x.val * z * D.s ∧
    (E.group : Set _) = dualProduct L E.s D.group ∧ E.IsElliptic}

/-- MW I.3.3 (3), finiteness in common matrix coordinates. -/
def EllipticFinitenessStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (M : DualSubgroup L), M.model.toMatrixLGroup.IsReductiveModel →
    ∀ (a : W → ComplexGL L.n) (D : EndoscopicDatum M.model a),
      (∀ x ∈ M.denominator, ∀ g ∈ L.group, Commute x.val g.1) ∧
      ∀ z ∈ center M.model.toMatrixLGroup, (M.ellipticClasses D z).Finite

end Langlands.Endoscopy.MW
