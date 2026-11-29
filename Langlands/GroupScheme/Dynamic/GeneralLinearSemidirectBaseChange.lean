import Langlands.GroupScheme.Dynamic.GeneralLinearDecompositionBaseChange
import Langlands.GroupScheme.Dynamic.SemidirectDecomposition

/-! # The `GL_n` block semidirect product and its base change -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

namespace Langlands.GroupScheme.GeneralLinear

variable (n : Type) [Fintype n] [DecidableEq n] (R : CommRingCat.{u})

/-- The block parabolic as a semidirect product, with the block Levi acting by conjugation. -/
def blockSemidirectMultiplicationIso (e : n → ℤ) :
    (Dynamic.centralizerAdjointAction (isRepresentedBy_centralizer_diagonalCocharacter n R e)
      (isRepresentedBy_unipotent_diagonalCocharacter n R e)).semidirectProduct ≅
      blockParabolicScheme n R e :=
  Dynamic.semidirectProductIso (isRepresentedBy_parabolic_diagonalCocharacter n R e)
    (isRepresentedBy_centralizer_diagonalCocharacter n R e)
    (isRepresentedBy_unipotent_diagonalCocharacter n R e)

/-- The underlying map of the block semidirect product isomorphism is block multiplication. -/
theorem blockSemidirectMultiplicationIso_hom (e : n → ℤ) :
    (blockSemidirectMultiplicationIso n R e).hom.hom.hom = (blockMultiplicationIso n R e).hom :=
  Dynamic.semidirectProductIso_hom (isRepresentedBy_parabolic_diagonalCocharacter n R e)
    (isRepresentedBy_centralizer_diagonalCocharacter n R e)
    (isRepresentedBy_unipotent_diagonalCocharacter n R e)

variable {n R} {R' : CommRingCat.{u}} (b : Spec R' ⟶ Spec R) (e : n → ℤ)

/-- The pulled-back block semidirect product is the block semidirect product over the new ring. -/
def blockSemidirectBaseChangeIso :
    (GroupScheme.baseChange b).obj
        (Dynamic.centralizerAdjointAction (isRepresentedBy_centralizer_diagonalCocharacter n R e)
          (isRepresentedBy_unipotent_diagonalCocharacter n R e)).semidirectProduct ≅
      (Dynamic.centralizerAdjointAction (isRepresentedBy_centralizer_diagonalCocharacter n R' e)
        (isRepresentedBy_unipotent_diagonalCocharacter n R' e)).semidirectProduct :=
  (GroupScheme.baseChange b).mapIso (blockSemidirectMultiplicationIso n R e) ≪≫
    blockParabolicBaseChangeIso b e ≪≫ (blockSemidirectMultiplicationIso n R' e).symm

/-- The block semidirect product comparison commutes with multiplication in the parabolic. -/
theorem blockSemidirectBaseChangeIso_hom_comp :
    (blockSemidirectBaseChangeIso b e).hom ≫ (blockSemidirectMultiplicationIso n R' e).hom =
      (GroupScheme.baseChange b).map (blockSemidirectMultiplicationIso n R e).hom ≫
        (blockParabolicBaseChangeIso b e).hom := by
  simp only [blockSemidirectBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The underlying comparison is the product of the unipotent and Levi comparisons,
after identifying the pullback of their product with the product of the pullbacks. -/
theorem blockSemidirectBaseChangeIso_hom :
    (blockSemidirectBaseChangeIso b e).hom.hom.hom =
      (Functor.Monoidal.μIso (Over.pullback b)
        (blockUnipotentScheme n R e).X (blockLeviScheme n R e).X).inv ≫
        ((blockUnipotentBaseChangeIso b e).hom.hom.hom ⊗ₘ
          (blockLeviBaseChangeIso b e).hom.hom.hom) := by
  let productComparison := Functor.Monoidal.μIso (Over.pullback b)
    (blockUnipotentScheme n R e).X (blockLeviScheme n R e).X
  let uOver : (Over.pullback b).obj (blockUnipotentScheme n R e).X ⟶
      (blockUnipotentScheme n R' e).X :=
    (blockUnipotentBaseChangeIso b e).hom.hom.hom
  let zOver : (Over.pullback b).obj (blockLeviScheme n R e).X ⟶
      (blockLeviScheme n R' e).X :=
    (blockLeviBaseChangeIso b e).hom.hom.hom
  let comparisonOver : (Over.pullback b).obj
      ((blockUnipotentScheme n R e).X ⊗ (blockLeviScheme n R e).X) ⟶
        (blockUnipotentScheme n R' e).X ⊗ (blockLeviScheme n R' e).X :=
    (blockSemidirectBaseChangeIso b e).hom.hom.hom
  change comparisonOver = productComparison.inv ≫ (uOver ⊗ₘ zOver)
  apply productComparison.eq_inv_comp.mpr
  let multiplication := blockMultiplicationIso n R' e
  let parabolicOver : (Over.pullback b).obj (blockParabolicScheme n R e).X ⟶
      (blockParabolicScheme n R' e).X :=
    (blockParabolicBaseChangeIso b e).hom.hom.hom
  let sourceMultiplication : (blockUnipotentScheme n R e).X ⊗ (blockLeviScheme n R e).X ⟶
      (blockParabolicScheme n R e).X :=
    (blockSemidirectMultiplicationIso n R e).hom.hom.hom
  let targetMultiplication : (blockUnipotentScheme n R' e).X ⊗ (blockLeviScheme n R' e).X ⟶
      (blockParabolicScheme n R' e).X :=
    (blockSemidirectMultiplicationIso n R' e).hom.hom.hom
  have multiplicationSquare :=
    congrArg (fun f => f.hom.hom) (blockSemidirectBaseChangeIso_hom_comp b e)
  simp only [Grp.comp_hom_hom] at multiplicationSquare
  have underlyingSquare : comparisonOver ≫ targetMultiplication =
      (Over.pullback b).map sourceMultiplication ≫ parabolicOver := multiplicationSquare
  have sourceFormula : sourceMultiplication = (blockMultiplicationIso n R e).hom :=
    blockSemidirectMultiplicationIso_hom n R e
  have targetFormula : targetMultiplication = multiplication.hom :=
    blockSemidirectMultiplicationIso_hom n R' e
  rw [sourceFormula, targetFormula] at underlyingSquare
  apply (cancel_mono multiplication.hom).mp
  rw [Category.assoc, underlyingSquare]
  exact blockMultiplicationIso_hom_baseChange b e

end Langlands.GroupScheme.GeneralLinear
