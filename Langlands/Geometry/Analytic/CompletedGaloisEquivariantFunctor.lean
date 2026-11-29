import Langlands.Geometry.Analytic.CompletedGaloisAnalyticAction
import Langlands.Geometry.Analytic.GroundFieldExtensionEquivariantFunctor

/-! # Completed scalar extension as an absolute Galois equivariant functor -/

noncomputable section

open CategoryTheory
open Langlands.GaloisRepresentation.HodgeTate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

/-- Scalar extension to the completed algebraic closure with its absolute Galois action.
The maps are scalar extensions of the analytic maps over the original field. -/
def completedGaloisEquivariantScalarExtension :
    (of F).CompatibleAnalyticCategory.{u, v} ⥤
      Action SpaceOverField.{u, v} (Field.absoluteGaloisGroup F) where
  obj X := ⟨completedScalarExtension p F X, Aut.toEnd.comp (completedGaloisAnalyticAction p F X)⟩
  map f :=
    ⟨(scalarExtendedFunctor (completedFieldEmbedding p F)).map f, fun σ => by
      unfold completedGaloisAnalyticAction
      exact scalarExtendedFunctor_coefficientLift (completedFieldEmbedding p F) f _⟩
  map_id X := Action.Hom.ext ((scalarExtendedFunctor (completedFieldEmbedding p F)).map_id X)
  map_comp f g :=
    Action.Hom.ext ((scalarExtendedFunctor (completedFieldEmbedding p F)).map_comp f g)

/-- Viewing the equivariant scalar extension as an action by automorphisms
recovers the completed Galois action. -/
theorem completedGaloisEquivariantScalarExtension_ρAut
    (X : (of F).CompatibleAnalyticCategory.{u, v}) :
    ((completedGaloisEquivariantScalarExtension p F).obj X).ρAut =
      completedGaloisAnalyticAction p F X :=
  MonoidHom.ext fun _ => Aut.ext (Iso.ext rfl)

end Langlands.Analytic.SpaceOverField
