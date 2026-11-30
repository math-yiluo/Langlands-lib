import Langlands.AbelianScheme.JacobianQuotientStatement
import Langlands.AbelianScheme.CurveAlbaneseExistenceStatement
import Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement
import Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationStatement

/-! # Abelian varieties as quotients of Jacobians from three curve statements -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Existence of Albanese pairs of curves, the existence of curves with geometrically connected
multiplication preimages, and the generation property of such curves together show that every
abelian variety over an infinite field is a quotient of a Jacobian. -/
theorem jacobianQuotient_of_curveStatements
    (hJ : CurveAlbaneseExistenceStatement.{u})
    (hC : ConnectedMultiplicationPreimageCurveStatement.{u})
    (hG : ConnectedMultiplicationPreimageGenerationStatement.{u}) :
    JacobianQuotientStatement.{u} := by
  intro k _ _ A
  obtain ⟨C, c, i, hc, hi, hconn⟩ := hC k A
  obtain ⟨J, F, hF⟩ := hJ k C c hc
  obtain ⟨f, hf, -⟩ := hF.2.2 A (curveDifference A c i hi)
    (curveDifference_comp_hom A c i hi) (diagonal_comp_curveDifference A c i hi)
  exact ⟨C, c, J, F, f, hc, hF, hG k A C c i hi hc hconn J f F hf⟩

end Langlands.AbelianScheme
