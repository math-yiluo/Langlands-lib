import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Rational images of ordinary endoscopic Lie algebra rows -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- With compatible kernels and one rational image in the quasi-split group, the
pinned map respects the roots, the rows are exactly the elements with rational
images in that group, and any such image works for the whole stable class. -/
def OrdinaryRationalImagesStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ (C : OrdinaryContext K G S H) (ψ : UnitaryAdditiveCharacter F)
      (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ), C.Compatible P R Q →
      (∃ y z, Nonempty (C.ImageAt y z)) →
      C.CarriesRoots ∧
      (∀ y, y ∈ C.Rows ↔ ∃ z, Nonempty (C.ImageAt y z)) ∧
      ∀ y z, C.ImageAt y z → ∀ y' ∈ stable H K y, Nonempty (C.ImageAt y' z)

end Langlands.Endoscopy.LieKernel
