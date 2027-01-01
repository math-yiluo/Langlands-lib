import Langlands.Endoscopy.LieTrace.OrbitalDiscriminant
import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Weighted.RadicalDeterminant

/-! # The radical determinant at equisingular elements -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The determinant of the adjoint action on the radical accounts for the
change of the orbital discriminant from a Levi to the ambient Lie algebra.
The hypothesis concerns only the kernel of the ambient adjoint action. -/
def OrbitalRadicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom],
    IsConnectedReductive G → Pairing G →
    ∀ (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
      (l : L ⟶ G) (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (z : Space L),
    LinearMap.ker (ad F _ (Lie.targetMapLinear l F z)) ≤ LinearMap.range (Lie.targetMapLinear l F) →
    ∀ m : rationalPoints L,
      let U := LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F)
      let D := LinearMap.det ((ad F _ (Lie.targetMapLinear l F (m • z))).restrict
        (RadicalDeterminant.ad_mem_radical ν l hl (m • z)))
      D ≠ 0 ∧ orbitalDiscriminant F (Lie.targetMapLinear l F z) =
        orbitalDiscriminant F z * (-1) ^ Module.finrank F U * D ^ 2

end Langlands.Endoscopy.LieTrace
