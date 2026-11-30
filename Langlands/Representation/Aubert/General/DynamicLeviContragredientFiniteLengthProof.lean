import Langlands.Representation.Aubert.General.PrerequisiteStatements
import Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof
import Langlands.Representation.Aubert.General.DynamicLeviTopology
import Langlands.Representation.Smooth.Contragredient.FiniteLengthProof

/-!
# Smooth contragredients of finite-length representations of a dynamic Levi: proof

For a cocharacter `χ` of a connected reductive group `G` over a nonarchimedean local field `F`,
the actual subgroup `Z(χ)(F) ≤ G(F)`, with the subspace topology of the point topology
`rationalPointTopology F G.X`, has compact open subgroups cofinal among its open subgroups
(`dynamicCentralizer_compactOpenCofinal`). Every finite-length smooth complex representation of
`Z(χ)(F)` is admissible (`dynamicLeviFiniteLengthAdmissible`, Renard VI.6.3 applied to the
Levi), and the smooth contragredient of an admissible finite-length smooth complex
representation of such a group has finite length
(`SmoothRep.contragredient_hasFiniteLength`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General

universe u uV

/-- **Smooth contragredients of finite-length representations of every dynamic Levi `Z(χ)(F)`
have finite length.** For every nonarchimedean local field `F`, every connected reductive `G`
over `F`, every cocharacter `χ` and every topological-group structure on `G(F)` for its point
topology, the actual smooth contragredient of a finite-length smooth complex representation of
the actual subgroup `Z(χ)(F) ≤ G(F)`, with the subspace topology, has finite length. -/
theorem dynamicLeviContragredientFiniteLength :
    DynamicLeviContragredientFiniteLengthStatement.{u, uV} := by
  intro F _ _ _ _ G hG χ
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  change ∀ [IsTopologicalGroup (RationalPoint F G.X)],
    ContragredientPreservesFiniteLength.{u, uV}
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) :
        Subgroup (RationalPoint F G.X))
  intro _
  have hcof := dynamicCentralizer_compactOpenCofinal F G χ
  intro A hA
  exact A.contragredient_hasFiniteLength hcof
    (dynamicLeviFiniteLengthAdmissible.{u, uV} F G hG χ A hA) hA

end Langlands.Aubert.General
