import Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement
import Langlands.Correspondence.Laumon.UnramifiedLinesProof
import Langlands.Correspondence.Laumon.LisseLineSepClosedPoint

/-!
# The unramified line is geometrically trivial

This module proves `UnramifiedLineGeometricTrivialStatement` (Laumon (1987), (2.1.2)): the
unramified line of a character, pulled back to any separably closed field, is isomorphic to the
unit.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The unramified line is geometrically trivial** (Laumon (2.1.2)). The stalk of
`unramifiedLine k ℓ χ` at the geometric point of `Spec k` is one-dimensional
(`unramifiedLineMonodromy`), so the derived pullback of its complex along every
`Spec Ω ⟶ Spec k`, `Ω` separably closed, is the unit
(`nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit`). -/
theorem unramifiedLineGeometricTrivial : UnramifiedLineGeometricTrivialStatement.{u} := by
  intro k _ _ ℓ _ χ Ω _ _ φ
  exact nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit Ω ℓ (unramifiedLine k ℓ χ)
    (unramifiedLineMonodromy k ℓ χ).1.1 φ

end Langlands.Henniart.Laumon
