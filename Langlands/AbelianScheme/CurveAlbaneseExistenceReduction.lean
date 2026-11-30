import Langlands.AbelianScheme.CurveAlbaneseExistenceStatement
import Langlands.AbelianScheme.CurveJacobianHomExtStatement
import Langlands.AbelianScheme.CurveJacobianFactorizationStatement

/-! # The Albanese pair of a curve from the universal property of its Jacobian -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Jacobian pair `(J, F)` of a smooth proper geometrically connected curve over a field is
an Albanese pair, granted the two halves of Milne, *Jacobian varieties*, Proposition 6.4 and
Remark 6.5: homomorphisms out of `J` are determined after composing with `F`
(`CurveJacobianHomExtStatement`), and every morphism `C ×_k C ⟶ B` vanishing on the diagonal
factors through `F` (`CurveJacobianFactorizationStatement`). -/
theorem curveAlbaneseExistence_of_curveJacobianStatements
    (hU : CurveJacobianHomExtStatement.{u}) (hE : CurveJacobianFactorizationStatement.{u}) :
    CurveAlbaneseExistenceStatement.{u} := by
  intro k _ C c ⟨_, _, _⟩
  obtain ⟨J, F, hJF⟩ := exists_isCurveJacobianPair c
  refine ⟨J, F, IsCurveJacobianPair.comp_hom c hJF, IsCurveJacobianPair.diagonal_comp c hJF,
    fun B φ hφ₁ hφ₂ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hE k C c J F hJF B φ hφ₁ hφ₂
  exact ⟨f, hf, fun g hg ↦ hU k C c J F hJF B g f (hg.trans hf.symm)⟩

end Langlands.AbelianScheme
