import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.LieTrace.Transfer

/-! Ordinary Lie algebra transfer from the relative Fourier kernel identity. -/

namespace Langlands.Endoscopy.LieTrace
open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj
universe u

/-- Matching arbitrary source tests with the specified ordinary Lie factor. -/
def OrdinaryImplicationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → C.Compatible P R Q → OrdinaryComparison K D P Q →
      Converges P ∧ Converges Q ∧ OrdinaryTransfer K D P Q

end Langlands.Endoscopy.LieTrace
