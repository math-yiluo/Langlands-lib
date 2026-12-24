import Langlands.Endoscopy.MW.DualTorusCentralizer

/-! # The Levi inside a product datum and its reverse commutant -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u

/-- MW I.3.3 (1) and recovery under I.3.4 in complex torus coordinates. -/
def ProductLeviStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (M : DualSubgroup L) (D : EndoscopicDatum M.model a)
    (E : EndoscopicDatum L a), E.s * D.s⁻¹ ∈ center M.model.toMatrixLGroup →
    (E.group : Set _) = dualProduct L E.s D.group →
    ∀ {H : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom H.X.hom]
      [Smooth H.X.hom] [ConnectedSpace H.X.left]
      (ρ : MatrixRepresentation H (Fin L.n)) [Mono ρ.hom.hom],
    ρ.rationalMatrix.range = E.dual →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of ℂ))} (i : T.toGrp ⟶ H),
    IsSplitSubtorus i →
    let A : Set (ComplexGL L.n) := Set.range (ρ.restrict i).rationalMatrix
    A ⊆ M.jointCenter → M.model.dual = L.dual ⊓ Subgroup.centralizer A →
    M.IsJointLevi ∧ D.dual = E.dual ⊓ Subgroup.centralizer A ∧
    D.dual = E.dual ⊓ M.model.dual ∧ D.group = E.group ⊓ M.group ∧
    (D.IsElliptic ↔ fixedCenterComponent D.group =
      connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1) ∧
    ∃ C : DatumLevi E, C.group = D.group ∧ C.reverseGroup ≤ M.group ∧
      (D.IsElliptic ↔ C.reverseGroup = M.group)

end Langlands.Endoscopy.MW
