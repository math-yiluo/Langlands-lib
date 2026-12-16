import Langlands.GroupScheme.Lie.RelativeKernelSheaf
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationZariski
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties

/-! # Zariski gluing of relative Lie schemes -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.Lie

/-- Affine representability of the relative identity kernel with its conjugation
action is local on the base for the Zariski topology. -/
theorem relativeVectorGluing : RelativeVectorGluingStatement.{u} := by
  intro S G 𝒰 h
  let V := fun i => (h i).some
  let X := fun i => (V i).X
  let e := fun i => (V i).yonedaIso ≪≫ relativeKernelBaseChangeIso G (𝒰.f i)
  obtain ⟨Y, ⟨a⟩⟩ := LocalRepresentation.exists_representation_zariski
    (relativeKernelPresheaf_isSheaf G Scheme.zariskiTopology) 𝒰 X e
  have ha : IsAffineHom Y.hom := by
    set_option backward.isDefEq.respectTransparency false in
      exact LocalRepresentation.property_of_local_representations
        (@IsAffineHom) Y a 𝒰 X e (fun i => (V i).affine)
  exact ⟨RelativeVector.ofYonedaIso ha a⟩

end Langlands.GroupScheme.Lie
