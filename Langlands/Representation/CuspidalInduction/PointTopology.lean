import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.Geometry.Building.KPMoyPrasadFiltration

/-! Use the canonical topology of the rational points in all
specializations. No topology on the coefficient field is involved. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
universe u
variable {F : Type u} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance affineSource : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance pointTopology : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

end CuspidalInduction.RootMotion
