import Langlands.Geometry.Analytic.CoefficientActionContinuityStatement
import Langlands.Geometry.Analytic.GroundFieldExtensionHausdorff
import Langlands.Geometry.Analytic.LocalizedSaturationEquivalence

/-! # Scalar extensions as spaces with a continuous semilinear coefficient action -/

noncomputable section

open CategoryTheory

set_option autoImplicit false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor localizedObjectEquiv)
open IndexedAffinoidAtlas.GroundFieldExtension (t2Space_chartSystem)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)

/-- Analytic spaces over `K` with Hausdorff underlying space. -/
def hausdorffCompatibleProperty (K : CompleteUltrametricField.{u}) :
    ObjectProperty K.CompatibleAnalyticCategory.{u, v} :=
  fun X => T2Space (K.underlyingSpace.obj X)

/-- Analytic scalar extension preserves Hausdorff underlying spaces. -/
theorem t2Space_scalarExtendedSpace (X : K.CompatibleAnalyticCategory.{u, v})
    (hX : T2Space (K.underlyingSpace.obj X)) :
    T2Space (underlyingSpaceFunctor.obj (scalarExtendedSpace e X)) := by
  obtain ⟨A, rfl⟩ := localizedObjectEquiv.surjective X
  let := e.normedAlgebra
  let : T2Space A.presentation.space := hX
  exact t2Space_chartSystem K.carrier L.carrier A.presentation.atlas

/-- An object of the localization of saturated atlases with Hausdorff underlying space
corresponds under the saturation equivalence to a Hausdorff analytic space. The
saturation counit is an isomorphism of underlying spaces. -/
theorem hausdorffCompatibleProperty_saturationInverse (K : CompleteUltrametricField.{u})
    (Y : SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v} (K := K))
    (hY : T2Space (SaturatedAtlasPresentation.localizedSpaceFunctor.obj Y)) :
    hausdorffCompatibleProperty.{u, v} K
      ((CompatibleAtlasPresentation.localizedSaturationEquivalence.{u, max u v}
        (K := K)).inverse.obj Y) := by
  let S := CompatibleAtlasPresentation.localizedSaturationEquivalence.{u, max u v} (K := K)
  let i := SaturatedAtlasPresentation.localizedSpaceFunctor.mapIso (S.counitIso.app Y)
  have hs := Functor.congr_obj
    (CompatibleAtlasPresentation.localizedSaturationEquivalence_spaceFunctor (K := K))
    (S.inverse.obj Y)
  change T2Space (CompatibleAtlasPresentation.localizedSpaceFunctor.obj (S.inverse.obj Y))
  rw [← hs]
  have : T2Space (SaturatedAtlasPresentation.localizedSpaceFunctor.obj ((𝟭 _).obj Y)) := hY
  exact (TopCat.homeoOfIso i).isEmbedding.t2Space

variable (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)

/-- Scalar extension of Hausdorff analytic spaces, with the action of a topological group
through isometric coefficient automorphisms having continuous orbits, as a functor to
spaces with a continuous semilinear action. The continuity tests are supplied by
`CoefficientActionContinuityStatement`. -/
def coefficientSemilinearGSpaceFunctor :
    (hausdorffCompatibleProperty.{u, v} K).FullSubcategory ⥤ SemilinearGSpace.{u, v} G :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ coefficientEquivariantScalarExtension e ⋙ Action.res _ φ)
    fun X => ⟨t2Space_scalarExtendedSpace e X.obj X.property, hc e X.obj G φ X.property hφ⟩

/-- Forgetting the continuity tests recovers equivariant scalar extension restricted to
the acting group. -/
theorem coefficientSemilinearGSpaceFunctor_ι :
    coefficientSemilinearGSpaceFunctor e hc G φ hφ ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ coefficientEquivariantScalarExtension e ⋙ Action.res _ φ :=
  rfl

/-- The underlying analytic space is the scalar extension. -/
theorem coefficientSemilinearGSpaceFunctor_obj_V
    (X : (hausdorffCompatibleProperty.{u, v} K).FullSubcategory) :
    ((coefficientSemilinearGSpaceFunctor e hc G φ hφ).obj X).obj.V =
      scalarExtendedSpace e X.obj :=
  rfl

/-- The action of a group element is the coefficient lift of its automorphism. -/
theorem coefficientSemilinearGSpaceFunctor_obj_ρ
    (X : (hausdorffCompatibleProperty.{u, v} K).FullSubcategory) (g : G) :
    (((coefficientSemilinearGSpaceFunctor e hc G φ hφ).obj X).obj.ρ g).asHom =
      coefficientLift e X.obj (φ g) :=
  rfl

end Langlands.Analytic.SpaceOverField
