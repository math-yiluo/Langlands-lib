import Langlands.Geometry.Analytic.FixedFieldEtaleQuasiEtaleTransfer
import Langlands.Geometry.Analytic.CompletedGaloisEquivariantSite

/-!
# Quasi-étale transfer along completed Galois scalar extension

Let `F` be a finite extension of `ℚ_p` with a complete ultrametric norm. The completed scalar
extension `completedGaloisSemilinearExtension p F` sends a Hausdorff analytic space over `F`
to its scalar extension to the completed algebraic closure with the continuous semilinear
action of the absolute Galois group of `F`. On arrows it is the scalar extension of the
analytic map along `completedFieldEmbedding p F`. Hence, by
`quasiEtaleTransfer_scalarExtendedFunctor_map`, the underlying arrow of the extension of an
arrow with étale saturation satisfies `QuasiEtaleTransfer`, provided change of ground field
preserves étale maps (`GroundFieldExtensionEtaleStatement`).
-/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

/-- The completed Galois scalar extension of an arrow between Hausdorff spaces over `F` whose
saturation is étale transfers quasi-étale test arrows. -/
theorem quasiEtaleTransfer_completedGaloisSemilinearExtension_map
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    {X' X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory} (t : X' ⟶ X)
    (ht : etale ((localizedSaturationFunctor (K := (of F).carrier)).map t.hom)) :
    QuasiEtaleTransfer
      (SemilinearGSpace.forget.map ((completedGaloisSemilinearExtension.{u, v} p F).map t)) :=
  quasiEtaleTransfer_scalarExtendedFunctor_map (completedFieldEmbedding p F) hE t.hom ht
    X'.property

end Langlands.Analytic.SpaceOverField
