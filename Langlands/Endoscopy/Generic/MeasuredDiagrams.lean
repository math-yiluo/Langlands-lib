import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # A finite family of measured linear correspondences for ordinary Lie transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Linear coordinates on the two regular Cartans identified with the same Cartan of
`S`. Both identifications carry the given self-dual measures to its self-dual measure. -/
structure MeasuredDiagram {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ) where
  y : Space H
  x : Space G
  d : C.Diagram y x
  left : Cartan G x ≃ₗ[F] Cartan S d.z
  right : Cartan H y ≃ₗ[F] Cartan S d.z
  inner : d.X.Induces d.target.Z d.b left
  admissible : d.target.Y.Induces d.target.Z d.target.a right
  left_measure : MeasurePreserving left (P.dZ x) (R.dZ d.z)
  right_measure : MeasurePreserving right (Q.dZ y) (R.dZ d.z)

/-- The ordinary image relation on the rows is a finite union of rational
saturations of linear identifications on the three regular loci. -/
def MeasuredDiagramsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ), C.Compatible P R Q →
    ∃ (n : ℕ) (A : Fin n → MeasuredDiagram C P R Q), ∀ D : OrdinaryData G H,
      OrdinaryGeometry C D → OrdinaryComparison K D P Q → ∀ y ∈ D.rows, ∀ x,
        D.image y x ↔ ∃ (i : Fin n) (t : Cartan S (A i).d.z)
          (g : rationalPoints G) (h : rationalPoints H),
          Regular G x ∧ Regular H y ∧ Regular S t.val ∧
          ((A i).left.symm t).val = g • x ∧ ((A i).right.symm t).val = h • y

end Langlands.Endoscopy.Generic
