import Langlands.AbelianScheme.PoincarePointFunctoriality
import Langlands.AbelianScheme.PoincareProductInversion
import Langlands.AbelianScheme.ProductReductionMap

/-! # The Poincaré bundle on `A × A^∨` at reduced points -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham

section Product

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
variable {S : Scheme.{u}} (A : AbelianScheme S)
variable (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
variable (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (evaluationA : Langlands.Scheme.Modules.tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
  structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (stability : PicardZeroPullbackStatement.{u})
variable (composition : PullbackTensorCompositionStatement.{u})
variable (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
variable (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
variable (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
variable (symmetry : PullbackTensorSymmetryStatement.{u})

/-- The pullback of the Poincaré bundle on `A ×_S A^∨` along a morphism is the
Poincaré bundle at the two components of that morphism. -/
def poincareOnProductPullbackIso {Z : Scheme.{u}}
    (m : Z ⟶ pullback A.X.hom (dualScheme A hA).hom) :
    (LineBundle.pullback m).obj (poincareOnProduct preservation A hA geometryA MA evaluationA
        stability composition unitCoherence associativity comparison symmetry) ≅
      poincarePoint A hA (m ≫ pullback.fst _ _) (m ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) :=
  LineBundle.pullbackCompEqIso m _ (by
    apply pullback.hom_ext
    · rw [Category.assoc, pairOver_left, pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pairOver_left, pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm) _

end Product

section Reduction

variable {R : Type u} [CommRing R] (I : Ideal R)
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (A : AbelianScheme (Spec (CommRingCat.of R))) (hA : HasDualScheme A)
  (hW : HasDualScheme (quotientBaseChange I A))

/-- On the reduction modulo `I`, the Poincaré bundle of `A` at a point lying
over two reduced points `x` of `A` and `y` of its dual is the Poincaré bundle of
the reduction of `A` at `x` and at the image of `y` in the dual of the
reduction. -/
theorem nonempty_poincarePoint_reduction {Z : Scheme.{u}}
    (x' : Z ⟶ A.X.left) (y' : Z ⟶ (dualScheme A hA).left)
    (h' : y' ≫ (dualScheme A hA).hom = x' ≫ A.X.hom)
    (x : Z ⟶ quotientReduction A.X.hom I) (y : Z ⟶ quotientReduction (dualScheme A hA).hom I)
    (hx : x' = x ≫ quotientReductionMap A.X.hom I)
    (hy : y' = y ≫ quotientReductionMap (dualScheme A hA).hom I)
    (hxy : y ≫ pullback.snd (dualScheme A hA).hom (quotientBaseMap I) =
      x ≫ pullback.snd A.X.hom (quotientBaseMap I)) :
    Nonempty (poincarePoint A hA x' y' h' ≅
      poincarePoint (quotientBaseChange I A) hW x
        (y ≫ (dualSchemeBaseChangeIso universality (quotientBaseMap I) A hA hW).hom.left)
        (by rw [Category.assoc, Over.w]; exact hxy)) := by
  obtain ⟨e⟩ := nonempty_poincarePoint_baseChange universality (quotientBaseMap I) A hA hW
    x y hxy
  exact ⟨poincarePointCongr A hA h' _ hx hy ≪≫ e⟩

end Reduction

end Langlands.AbelianScheme
