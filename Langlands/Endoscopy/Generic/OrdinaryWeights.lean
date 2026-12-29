import Langlands.Endoscopy.Generic.OrdinaryCover

/-! # Regularity of ordinary transfer weights along matching graphs -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The ordinary geometric and kernel comparisons imply measurability and
boundedness on each open measured matching graph between Cartans. -/
def OrdinaryWeightsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ) (L : Cartans G) (E : Cartans H),
    C.CarriesRoots → OrdinaryGeometry C D → C.Compatible P R Q → OrdinaryComparison K D P Q →
    GraphWeights D P Q L E

end Langlands.Endoscopy.Generic
