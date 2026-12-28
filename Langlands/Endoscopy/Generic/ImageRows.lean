import Langlands.Endoscopy.Generic.OrdinaryClasses

/-! # Ordinary images belong to the geometric row locus -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- Regularity of the quasi-split image implies nonvanishing of the pinned
root differentials on the transported tangent vector. -/
def ImageRowsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsAlgClosed K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) {y z}, C.ImageAt y z → y ∈ C.Rows

end Langlands.Endoscopy.Generic
