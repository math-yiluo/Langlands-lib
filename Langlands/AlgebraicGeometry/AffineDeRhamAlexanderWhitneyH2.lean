import Langlands.AlgebraicGeometry.AffineDeRhamAlexanderWhitney
import Langlands.AlgebraicGeometry.AffineDeRhamTotalComparison
import Langlands.Cohomology.Bicosimplicial.AlexanderWhitneyLowDegreeStatement
import Langlands.Cohomology.ModuleComplex.TotalCochainFlip

/-! # Degree-two cohomology of the affine product-cover comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 850000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

section Families

variable {R : Type u} [CommRing R] {P : Scheme.{u}} {I J : Type u}
  (A : I → P.Opens) (B : J → P.Opens) (f : P ⟶ Spec (CommRingCat.of R))

/-- The Čech–de Rham comparison induces an isomorphism in total degree two
from the degree-zero through degree-two Alexander–Whitney comparison on
the two Čech directions. -/
theorem quasiIsoAt_biCechExteriorToPaired
    (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u}) :
    QuasiIsoAt (biCechExteriorToPaired A B f) 2 := by
  let a := (NatTrans.mapHomologicalComplex (biCechToPaired (R := R) A B) up).app
    (exteriorPresheafComplex f)
  change QuasiIsoAt (HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor _ up up).map a)
    up) 2
  apply quasiIsoAt_two_totalMap_of_rows
  intro p q hq
  let F := exteriorForms f p
  change QuasiIsoAt ((biCechToPaired A B).app F) q
  let : QuasiIsoAt (Bicosimplicial.alexanderWhitney (Cech.productCosimplicial A B F)) q :=
    hAW R (Cech.productCosimplicial A B F) q hq
  unfold biCechToPaired
  infer_instance

end Families

section AffineProduct

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (f : P ⟶ Spec (CommRingCat.of R))

/-- The comparison on the actual affine product cover induces an
isomorphism on degree-two cohomology under the Alexander–Whitney hypothesis. -/
theorem quasiIsoAt_biCechExteriorToAffineProduct
    (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u}) :
    QuasiIsoAt (biCechExteriorToAffineProduct hP U V f) 2 := by
  let : QuasiIsoAt (biCechExteriorToPaired (coverPreimages p₁ U)
      (coverPreimages p₂ V) f) 2 := quasiIsoAt_biCechExteriorToPaired _ _ _ hAW
  unfold biCechExteriorToAffineProduct
  infer_instance

/-- The degree-two product-cover comparison with values in the
explicit two-cocycle quotient on the actual affine product. -/
def biCechExteriorProductH2Iso [Smooth f] [IsSeparated f] [Finite U.I₀] [Finite V.I₀]
    (hAW : Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, u}) :
    (HomologicalComplex₂.total (biCechExteriorBicomplex
      (coverPreimages p₁ U) (coverPreimages p₂ V) f) up).homology 2 ≅
      ModuleCat.of R (H2 f (productAffineCover hP U V)) := by
  let := quasiIsoAt_biCechExteriorToAffineProduct hP U V f hAW
  exact isoOfQuasiIsoAt (biCechExteriorToAffineProduct hP U V f) 2 ≪≫
    exteriorCechTotalH2Iso f (productAffineCover hP U V)

end AffineProduct

end Langlands.AlgebraicGeometry.AffineCechDeRham
