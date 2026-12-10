import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceStatement

/-! # Harish-Chandra parameters from the Harish-Chandra isomorphism -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra

universe u

/-- The Harish-Chandra isomorphism implies that every algebra character of the center of
`U(𝔤)` has a Harish-Chandra parameter on a split Cartan subalgebra `𝔥`, for the
finite-dimensional complex Lie algebras `𝔤` of one universe. Knapp 1986, Proposition 8.21,
printed p. 224, from Theorems 8.18 and 8.19. -/
def HarishChandraParameterExistenceReductionStatement : Prop :=
  HarishChandraIsomorphismStatement.{u} → HarishChandraParameterExistenceStatement.{u}

end Langlands.RealReductive
