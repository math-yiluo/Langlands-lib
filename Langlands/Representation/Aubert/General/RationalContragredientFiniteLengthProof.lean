import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Smooth.Contragredient.FiniteLengthProof
import Langlands.Representation.Plancherel.RationalModerateGrowthUniformization

/-!
# Smooth contragredients of finite-length representations of `G(F)`: proof

For every connected reductive group `G` over a nonarchimedean local field `F`,
the smooth contragredient of every finite-length smooth complex representation
of `G(F) = RationalPoint F G.X`, with the point topology
`rationalPointTopology F G.X`, has finite length
(`RationalPointsContragredientFiniteLengthStatement`).

The proof applies the generic theorem `SmoothRep.contragredient_hasFiniteLength`
(finite length of the smooth dual of an admissible finite-length representation
of a group with compact-open cofinality) to the compact-open cofinality of the
point topology, `Plancherel.rationalPoint_compactOpenCofinal`, and to the
admissibility of finite-length representations of `G(F)`,
`rationalPointsFiniteLengthAdmissible` (Renard VI.6.3).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General

universe u uV

/-- **Smooth contragredients of finite-length representations of `G(F)` have
finite length.** For every nonarchimedean local field `F` and every connected
reductive group `G` over `F`, with the topology `rationalPointTopology F G.X` on
`G(F)` and any topological-group instance for it, the smooth contragredient of
every finite-length smooth complex representation of `G(F)` has finite length. -/
theorem rationalPointsContragredientFiniteLength :
    RationalPointsContragredientFiniteLengthStatement.{u, uV} := by
  intro F _ _ _ _ G hG
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  intro _
  let : Smooth G.X.hom := hG.smooth
  intro A hA
  exact A.contragredient_hasFiniteLength
    (Plancherel.rationalPoint_compactOpenCofinal F G)
    (rationalPointsFiniteLengthAdmissible.{u, uV} F G hG A hA) hA

end Langlands.Aubert.General
