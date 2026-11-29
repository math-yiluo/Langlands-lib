import Langlands.Representation.Aubert.General.PrerequisiteStatements
import Langlands.Representation.Aubert.General.IrreducibleInductionFiniteLengthStatement
import Langlands.Representation.Aubert.General.DynamicInductionExactness
import Langlands.Representation.Smooth.FiniteLengthInduction
import Langlands.Representation.Aubert.General.DynamicIrreducibleInductionFiniteLengthReduction
import Langlands.Representation.Aubert.General.RationalSupercuspidalInductionFiniteLengthProof

/-!
# Finite length of the actual dynamic normalized induction

Renard VI.6.2: for a connected reductive group over a nonarchimedean local field
and a cocharacter `χ`, the actual normalized induction functor
`SmoothRep ℂ Z(χ)(F) ⥤ SmoothRep ℂ G(F)` of `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)`, with the
pinned point topology on `G(F)`, preserves finite length.

The irreducible case (the Lemma of Renard VI.6.2) and the exactness of the functor
give the general case by induction on length
(`dynamicInductionFiniteLength_of_irreducible`). The irreducible case follows from
the finite-length assertion of Renard VI.5.4 through
`dynamicIrreducibleInductionFiniteLengthReduction`, and that assertion is
`RationalPointFamily.rationalSupercuspidalInductionFiniteLength`.
-/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General

/-- The irreducible case of Renard VI.6.2, together with the proved exactness of
the actual dynamic normalized induction, gives finite-length preservation, with
the same binders and independent universes. -/
theorem dynamicInductionFiniteLength_of_irreducible
    (hirr : DynamicInductionIrreducibleFiniteLengthStatement.{u, uV}) :
    DynamicInductionFiniteLengthStatement.{u, uV} := by
  intro F _ _ _ _ G hG χ
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  intro _ _ hU
  exact SmoothRep.preservesFiniteLength_of_irreducibles _
    (dynamicInductionExactness.{u, uV} F G hG χ hU) (hirr F G hG χ hU)

/-- **Normalized parabolic induction preserves finite length** (Renard VI.6.2).
For every nonarchimedean local field `F`, every connected reductive `G` over `F`
and every cocharacter `χ`, the actual normalized induction functor
`SmoothRep ℂ Z(χ)(F) ⥤ SmoothRep ℂ G(F)` of `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)` sends
finite-length representations to finite-length representations. The irreducible
case comes from Renard VI.5.4, taken at carrier universe `max (u + 1) uV`. -/
theorem dynamicInductionFiniteLength :
    DynamicInductionFiniteLengthStatement.{u, uV} :=
  dynamicInductionFiniteLength_of_irreducible
    (dynamicIrreducibleInductionFiniteLengthReduction.{u, uV}
      RationalPointFamily.rationalSupercuspidalInductionFiniteLength.{u, max (u + 1) uV})

end Langlands.Aubert.General
