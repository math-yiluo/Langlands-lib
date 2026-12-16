import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.StabilizerTransport

/-! # The universal centralizer and its pullback along a section -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
  (b : SchemeAction G (Lie.vectorScheme G)) {C : Over (Spec R)}

/-- The family `I` for the adjoint action on the Lie scheme. -/
abbrev universalCentralizer : GroupScheme (Lie.vectorScheme G).left :=
  stabilizerGroup b

/-- The inclusion of `I` in the constant family with fibre `G` over the Lie scheme. -/
abbrev universalCentralizerInclusion :
    universalCentralizer b ⟶ (baseChange (Lie.vectorScheme G).hom).obj G :=
  stabilizerHom b

/-- The group `J` over the parameter scheme, using the Kostant section `ε`. -/
abbrev regularCentralizer (ε : C ⟶ Lie.vectorScheme G) : GroupScheme C.left :=
  fibreGroup b ε

/-- The section realizes `J` as a subgroup of the pullback of `G` to `C`. -/
abbrev regularCentralizerInclusion (ε : C ⟶ Lie.vectorScheme G) :
    regularCentralizer b ε ⟶ (baseChange C.hom).obj G :=
  fibreInclusion b ε

end Langlands.Ngo
