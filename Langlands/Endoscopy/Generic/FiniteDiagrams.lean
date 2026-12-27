import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.GroupScheme.HomConjugacy

/-! # Finitely many ordinary torus diagrams up to rational conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- Compare the three embedded tori and both isomorphisms of an ordinary diagram.
The Lie elements are allowed to vary, as is the choice of lift in the cover. -/
structure DiagramConjugacy {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y x v z} (d : C.Diagram y x) (e : C.Diagram v z) where
  X : d.X.T ≅ e.X.T
  Y : d.target.Y.T ≅ e.target.Y.T
  Z : d.target.Z.T ≅ e.target.Z.T
  source : HomConjugate d.X.i (CommGroupScheme.groupHom X.hom ≫ e.X.i)
  target : HomConjugate d.target.Y.i (CommGroupScheme.groupHom Y.hom ≫ e.target.Y.i)
  middle : HomConjugate d.target.Z.i (CommGroupScheme.groupHom Z.hom ≫ e.target.Z.i)
  inner : X.hom ≫ e.b.hom = d.b.hom ≫ Z.hom
  admissible : Y.hom ≫ e.target.a.hom = d.target.a.hom ≫ Z.hom

/-- A finite family of actual diagrams suffices for all pairs of Lie elements,
up to rational conjugation of the embedded tori with their identifications. -/
def FiniteDiagramsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → ∃ (n : ℕ) (d : Fin n → Σ y x, C.Diagram y x),
      ∀ y x (e : C.Diagram y x), ∃ i, Nonempty (DiagramConjugacy e (d i).2.2)

end Langlands.Endoscopy.Generic
