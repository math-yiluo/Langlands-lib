import Langlands.Representation.Aubert.General.PrerequisiteStatements
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Smooth.Admissibility.FiniteLengthReduction

/-!
# Finite length implies admissible for the rational points of reductive groups: proof

Every finite-length smooth complex representation of the rational points
`G(F) = RationalPoint F G.X` of a connected reductive group `G` over a
nonarchimedean local field `F`, with the point topology
`rationalPointTopology F G.X`, is admissible
(`RationalPointsFiniteLengthAdmissibleStatement`; the direction
"finite length ⇒ admissible" of Renard VI.6.3).

The proof applies the length induction
`SmoothRep.isAdmissible_of_finiteLength_of_irreducible` to Jacquet's theorem
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` (Renard VI.2.2)
at the same field and carrier universes.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General

universe u uV

/-- **Finite length implies admissible for `G(F)`** (Renard VI.6.3, the direction
"finite length ⇒ admissible"). For every nonarchimedean local field `F` and every
connected reductive group `G` over `F`, every finite-length smooth complex
representation of `G(F)`, with the topology `rationalPointTopology F G.X`, is
admissible. -/
theorem rationalPointsFiniteLengthAdmissible :
    RationalPointsFiniteLengthAdmissibleStatement.{u, uV} := by
  intro F _ _ _ _ G hG
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  exact SmoothRep.isAdmissible_of_finiteLength_of_irreducible
    (Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, uV} F G hG)

end Langlands.Aubert.General
