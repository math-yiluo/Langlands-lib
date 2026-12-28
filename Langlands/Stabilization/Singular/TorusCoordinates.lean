import Langlands.Endoscopy.Weighted.LieGeometricCoordinates
import Langlands.Endoscopy.Weighted.ToralConjugation

/-! # Matching cocharacters by geometric conjugation of maximal tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy.Weighted GeometricLie
set_option autoImplicit false

/-- For a rational chamber, a conjugation of maximal tori determines
coordinates with the Weyl comparison required for the matching action. -/
def TorusCoordinatesStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : DiagramPinned F K), IsConnectedReductive M.group → M.RationalChamber →
    IsMaximalTorus M.pin.inclusion →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ M.group),
    IsMaximalTorus i →
    (∃ g c, ConjugatesTori K i M.pin.inclusion g c) ∧
    ∀ (g : Points K M.group) (c : baseChanged F K T ≅ baseChanged F K M.pin.torus),
      ConjugatesTori K i M.pin.inclusion g c →
      ∃ A : LieGeometricCoordinates M T, ∀ y : M.datum.Y, A.ident y ≫ c.hom = y

end Langlands.Stabilization.Singular
