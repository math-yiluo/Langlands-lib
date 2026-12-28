import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # The ordinary row locus on rational Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- On each Cartan of the target the geometric row locus is open and has
full measure for every additive Haar measure. -/
def OrdinaryLocusStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive H →
    ∀ x, Regular H x → ∀ dV : Measure (Cartan H x), dV.IsAddHaarMeasure →
      IsOpen {v : Cartan H x | v.val ∈ C.Rows} ∧ ∀ᵐ v : Cartan H x ∂dV, v.val ∈ C.Rows

end Langlands.Endoscopy.Generic
