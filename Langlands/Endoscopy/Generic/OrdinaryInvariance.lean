import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Invariance of the image relation and ordinary Lie transfer factor -/

namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

/-- Rational source conjugation preserves the image relation. Under the kernel
comparison the factor is invariant under joint rational source conjugation
and stable translation of the row, including where it vanishes. -/
def OrdinaryInvarianceStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), OrdinaryGeometry C D →
    (∀ y x (g : rationalPoints G), D.image y (g • x) ↔ D.image y x) ∧
    (∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
      P.IsKernel → OrdinaryComparison K D P Q →
      ∀ y ∈ D.rows, ∀ v ∈ LieKernel.stable H K y, ∀ x (g : rationalPoints G),
        D.Δ v (g • x) = D.Δ y x)

end Langlands.Endoscopy.Generic
