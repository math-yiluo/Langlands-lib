import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Ordinary splitting factors at the trivial endoscopic element -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LieTrace
open scoped _root_.CategoryTheory.MonObj
universe u

/-- Root values on a regular diagram allow a splitting factor with the
trivial transported character when the endoscopic element is trivial. -/
def IdentityFactorsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), C.datum.s = 1 →
    ∀ {y x} (d : C.Diagram y x), ∃ c : OrdinaryContext.FactorChoice d, c.sT = 1

end Langlands.Endoscopy.Generic
