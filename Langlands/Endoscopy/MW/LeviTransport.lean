import Langlands.Endoscopy.MW.ReverseLevi
import Langlands.Endoscopy.MW.PairEquivalence

/-! # Transport of embedded endoscopic Levis and their reverse pairs -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}

/-- The embedded pair obtained by restriction with unchanged parameter and cocycle. -/
def DatumLevi.IsReversePair (C : DatumLevi E) (P : LeviPair L a) : Prop :=
  P.levi.group = C.reverseGroup ∧ P.levi.space = C.reverseSpace ∧
  P.datum.group = C.group ∧ P.datum.s = E.s ∧ P.datum.cocycle = E.cocycle ∧
  P.datum.IsElliptic

/-- Equivariance of the dual construction of MW I.3.4 on the embedded
Levis occurring in I.4.11, before passage to equivalence classes. -/
def LeviTransportStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (E : EndoscopicDatum L a),
    (∀ C : DatumLevi E, IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup} ↔
      ∃ P : LeviPair L a, C.IsReversePair P) ∧
    (∀ (F : EndoscopicDatum L a) (x : ComplexGL L.n), E.IsEquivalence F x →
      ∃ t : DatumLevi E ≃ DatumLevi F, ∀ C : DatumLevi E,
        (t C).group = ConjAct.toConjAct (x, (1 : W)) • C.group ∧
        fixedCenterComponent (t C).group = MulAut.conj x '' fixedCenterComponent C.group ∧
        (t C).reverseGroup = ConjAct.toConjAct (x, (1 : W)) • C.reverseGroup ∧
        (∀ D : DatumLevi F, t C = D ↔
          MulAut.conj (x, (1 : W)) '' C.reverseSpace = D.reverseSpace) ∧
        (∀ (D : DatumLevi F) (P Q : LeviPair L a), C.IsReversePair P → D.IsReversePair Q →
          (t C = D ↔ P.IsEquivalence Q x))) ∧
    (∃ ρ : E.aut →* Equiv.Perm (DatumLevi E),
      (∀ (x : E.aut) C, (ρ x C).group = ConjAct.toConjAct (x.val, (1 : W)) • C.group) ∧
      (∀ x : E.aut, x.val ∈ E.outKernel → ∃ y ∈ E.dual, ∀ C : DatumLevi E,
        (ρ x C).group = ConjAct.toConjAct (y, (1 : W)) • C.group)) ∧
    ∀ (P Q : LeviPair L a) (x : ComplexGL L.n), P.IsEquivalence Q x →
      ∀ y, P.IsEquivalence Q y ↔ y * x⁻¹ ∈ Q.aut

end Langlands.Endoscopy.MW
