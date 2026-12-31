import Langlands.Stabilization.Local.WeightedPadic.ApartmentAlignment
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.GroupScheme.Dynamic.LeviParabolicDefinitions

/-! # Extending a based action through twisted Levi coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- A based action for the Levi extends to the ambient group using the same
maximal split torus and the image of the given twisted point. The defining
cocharacter of the parabolic can be taken in that torus and fixed. -/
def LeviApartmentExtensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ M), IsMaximalSplitTorus t →
    ∀ A : BasedApartmentAction β t,
    let i := t ≫ L.levi ≫ L.incl
    IsMaximalSplitTorus i ∧
    (∃ B : BasedApartmentAction α i, B.σ = A.σ ∧ B.g = L.chart.j A.g) ∧
    ∃ ζ : cocharacterLattice T, ζ ≫ A.σ.hom = ζ ∧ IsCentral (CommGroupScheme.groupHom ζ ≫ t) ∧
      (Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy L.incl ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy (L.levi ≫ L.incl)

#check LeviApartmentExtensionStatement

end Langlands.Stabilization.Local.WeightedPadic
