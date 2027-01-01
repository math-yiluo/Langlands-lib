import Langlands.Endoscopy.MW.DatumConjugation
import Langlands.Endoscopy.MW.ReverseRestriction
import Langlands.Endoscopy.MW.RationalProducts

/-! # The reverse construction in specified dual Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}

/-- Both commutants of the fixed connected center match the given twisted Levi. -/
def DatumLevi.Placement (C : DatumLevi E) (M : DualSubgroup L) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ConjAct.toConjAct (x, (1 : W)) • C.reverseGroup = M.group ∧
    MulAut.conj (x, (1 : W)) '' C.reverseSpace = M.embedding.space

/-- Exact conjugation of the ambient datum, restriction to the conjugate
smaller extension and recovery of the ambient datum by the product at one. -/
def DatumLevi.Coordinates (C : DatumLevi E) {M : DualSubgroup L} (x : ComplexGL L.n)
    (F : EndoscopicDatum L a) (D : EndoscopicDatum M.model a) : Prop :=
  E.IsEquivalence F x ∧ F.s = MulAut.conj x E.s ∧
  D.group = ConjAct.toConjAct (x, (1 : W)) • C.group ∧ D.cocycle = a ∧
  D.IsElliptic ∧ ProductAt D 1 F

/-- Test a placement by the elliptic product and compare any two resulting pairs. -/
def ReverseCoordinatesStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (E : EndoscopicDatum L a), E.cocycle = a →
    ∀ (C : DatumLevi E) (M : DualSubgroup L), M.IsJointLevi → ∀ x : ComplexGL L.n,
      (C.Placement M x ↔ ∃ (F : EndoscopicDatum L a) (D : EndoscopicDatum M.model a),
        C.Coordinates x F D) ∧
      ∀ (N : DualSubgroup L), N.IsJointLevi → ∀ (y : ComplexGL L.n)
        (F H : EndoscopicDatum L a) (D : EndoscopicDatum M.model a)
        (R : EndoscopicDatum N.model a), C.Coordinates x F D → C.Coordinates y H R →
          LeviPair.IsEquivalence ⟨M.embedding, D⟩ ⟨N.embedding, R⟩ (y * x⁻¹)

end Langlands.Endoscopy.MW
