import Langlands.GroupScheme.Examples.HermitianRootSplitting
import Langlands.GroupScheme.Examples.HermitianRootRationalPoints
import Langlands.GroupScheme.GaloisPointRational

/-! # The splitting of the weighted Hermitian scheme on extended rational points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root Langlands.Shimura.AlgebraInvolution.SchemeModel
open SU3Root.SchemeModel (baseAffineTest rationalCoefficientEquiv)

attribute [local instance] sectionsSAlgebra sectionsScalarTower
  Algebra.TensorProduct.rightAlgebra

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {Middle : Type} [Fintype Middle] [DecidableEq Middle]
  (H : DiagonalForm (fieldInvolution k L) Middle)
  (w : Middle → Lˣ) (hw : ∀ i, (w i : L) = H.weight i)

/-- The morphism from the identity test over `Spec L`, viewed over `Spec k`, to the base
affine test of `Spec k`. -/
def rationalTestMap :
    (Over.map (scalarBaseMap k L)).obj (Over.mk (𝟙 (Spec (CommRingCat.of L)))) ⟶
      baseAffineTest k :=
  Over.homMk (scalarBaseMap k L) (by
    change scalarBaseMap k L ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) =
      𝟙 _ ≫ scalarBaseMap k L
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id,
      Category.id_comp])

/-- The first split coefficient over the identity test of `Spec L`, after restriction along
`rationalTestMap`, evaluates to the coefficient given by `rationalCoefficientEquiv`. -/
theorem coefficientSplit_tensorMap_rationalTestMap
    (m : SpecialLinear.WeilRoot.tensorAlgebra k L (baseAffineTest k)) :
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        ((coefficientSplit k L (Over.mk (𝟙 (Spec (CommRingCat.of L))))
          (SpecialLinear.WeilRoot.tensorMap k L (rationalTestMap k L) m)).1) =
      rationalCoefficientEquiv k L m := by
  let f : SpecialLinear.WeilRoot.tensorAlgebra k L (baseAffineTest k) →+* L :=
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp
      ((RingHom.fst _ _).comp ((coefficientSplit k L
        (Over.mk (𝟙 (Spec (CommRingCat.of L))))).toRingHom.comp
          (SpecialLinear.WeilRoot.tensorMap k L (rationalTestMap k L))))
  have hf : ∀ l : L, f (algebraMap L _ l) = l := by
    intro l
    have h1 : SpecialLinear.WeilRoot.tensorMap k L (rationalTestMap k L) (algebraMap L _ l) =
        algebraMap L _ l :=
      AlgHom.commutes _ l
    have h2 : (coefficientSplit k L (Over.mk (𝟙 (Spec (CommRingCat.of L))))
        (algebraMap L _ l)).1 =
          algebraMap L (restrictedSections k L (Over.mk (𝟙 (Spec (CommRingCat.of L))))) l := by
      have h := QuasiSplitUnitary.tensorSplit_tmul
        (restrictedSections k L (Over.mk (𝟙 (Spec (CommRingCat.of L)))))
        (conjugation k L) (conjugation_ne_one k L) l 1
      rw [one_mul] at h
      exact congrArg Prod.fst h
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (algebraMap L (restrictedSections k L (Over.mk (𝟙 (Spec (CommRingCat.of L))))) l) =
          l := by
      change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of L))) ((Scheme.ΓSpecIso (CommRingCat.of L)).inv l)) = l
      rw [Scheme.Hom.id_appTop]
      exact (Scheme.ΓSpecIso (CommRingCat.of L)).inv_hom_id_apply l
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((coefficientSplit k L (Over.mk (𝟙 (Spec (CommRingCat.of L))))
        (SpecialLinear.WeilRoot.tensorMap k L (rationalTestMap k L) (algebraMap L _ l))).1) = l
    rw [h1, h2, h3]
  have hm : m = algebraMap L _ (rationalCoefficientEquiv k L m) := by
    conv_lhs => rw [← (rationalCoefficientEquiv k L).symm_apply_apply m]
    exact (rationalCoefficientEquiv k L).symm.commutes _
  change f m = _
  conv_lhs => rw [hm]
  exact hf _

/-- The base-change point of an extended rational point is the original rational point
restricted along `rationalTestMap`. -/
theorem baseChangePointsEquiv_rationalExtend
    (y : rationalPoints (groupScheme k L H w hw)) :
    GroupScheme.baseChangePointsEquiv (scalarBaseMap k L) (groupScheme k L H w hw)
        (Over.mk (𝟙 (Spec (CommRingCat.of L))))
        (GaloisPointComparison.rationalExtend k L _ y) =
      rationalTestMap k L ≫ GaloisPointComparison.rationalCoeffEquiv k _ y := by
  apply Over.OverMorphism.ext
  rw [GroupScheme.baseChangePointsEquiv_left, Over.comp_left,
    GaloisPointComparison.rationalCoeffEquiv_left]
  exact GaloisPointComparison.rationalExtend_fst k L _ y

/-- **The splitting on extended rational points.** For a rational point `y` of the weighted
Hermitian group scheme, the matrix in `SL(Index Middle)` over `L` of its scalar extension,
under the splitting `G_L ≅ SL(Index Middle)`, is the matrix of `y` given by
`rationalMatrixEquiv`. -/
theorem basePointsEquiv_rationalExtend (y : rationalPoints (groupScheme k L H w hw))
    (a b : Index Middle) :
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        ((basePointsEquiv k L H w hw (Over.mk (𝟙 (Spec (CommRingCat.of L))))
          (GaloisPointComparison.rationalExtend k L _ y) :
            Matrix (Index Middle) (Index Middle)
              Γ((Over.mk (𝟙 (Spec (CommRingCat.of L)))).left, ⊤)) a b) =
      ((rationalMatrixEquiv k L H w hw y).1 : Matrix (Index Middle) (Index Middle) L) a b := by
  rw [basePointsEquiv_apply, baseChangePointsEquiv_rationalExtend, pointsEquiv_naturality,
    Matrix.map_apply, coefficientSplit_tensorMap_rationalTestMap]
  unfold rationalMatrixEquiv
  simp only [MulEquiv.trans_apply]
  rw [specialUnitaryRingEquiv_val]
  rfl

end Langlands.GroupScheme.HermitianRoot.SchemeModel
