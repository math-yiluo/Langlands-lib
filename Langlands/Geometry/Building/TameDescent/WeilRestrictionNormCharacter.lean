import Langlands.Geometry.Building.TameDescent.WeilRestrictionAdjunction
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.GroupScheme.AffineWeilCharacterNorm

/-! # Evaluation of norm characters at rational points of a Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l]

private theorem tensorNormUnits_baseField (x : (l ⊗[k] k)ˣ) :
    Langlands.Algebra.tensorNormUnits k l k x =
      Units.map (Algebra.norm k : l →* k)
        (Units.map (Algebra.TensorProduct.rid k l l).toMonoidHom x) := by
  have he (y : l ⊗[k] k) :
      Algebra.TensorProduct.lid k l (Algebra.TensorProduct.comm k l k y) =
        Algebra.TensorProduct.rid k l l y := by
    induction y using TensorProduct.inductionOn with
    | tmul a c => simp
    | add a c ha hc => simp only [map_add, ha, hc]
  apply Units.ext
  change Algebra.norm k (Algebra.TensorProduct.comm k l k (x : l ⊗[k] k)) =
    Algebra.norm k (Algebra.TensorProduct.rid k l l (x : l ⊗[k] k))
  rw [← he]
  exact (Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid k l) _).symm

variable [FiniteDimensional k l]
  (D : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom D.X.hom]
  [LocallyOfFiniteType D.X.hom]

local instance : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom

/-- The norm character on a Weil restriction evaluates to the field norm of
the character value under the rational-point identification. -/
theorem rationalCharacterEval_weilNormCharacter (χ : rationalCharacters D)
    (x : rationalPoints (weilRestriction k l D)) :
    rationalCharacterEval (Additive.ofMul (AffineWeil.normCharacter k l D χ.toMul) :
      rationalCharacters (weilRestriction k l D)) x =
      Units.map (Algebra.norm k : l →* k)
        (rationalCharacterEval χ (weilRationalPointsEquiv k l D x)) := by
  let H := weilRestriction k l D
  let p := rationalCoeffEquiv k H x
  let A := CommAlgCat.of (CommRingCat.of k) k
  let B := CommAlgCat.of (CommRingCat.of l) l
  let a := CommAlgCat.ofHom (Algebra.TensorProduct.rid k l l).toAlgHom
  let q := AffineWeil.pointsEquiv k l D A p
  rw [rationalCharacterEval_coeff k H, rationalCharacterEval_coeff l D]
  change Gm.affineUnitsEquiv (CommRingCat.of k) A
      (p ≫ (AffineWeil.normCharacter k l D χ.toMul).hom.hom) =
    Units.map (Algebra.norm k : l →* k)
      (Gm.affineUnitsEquiv (CommRingCat.of l) B
        (D.affinePointsTarget χ.toMul B (D.affinePointMap a q)))
  rw [AffineWeil.normCharacter_affineUnits, tensorNormUnits_baseField]
  congr 1
  let R := CommRingCat.of l
  let y := D.affinePointsTarget χ.toMul _ q
  calc
    _ = Gm.affineUnitsEquiv R B (GroupScheme.affinePointMap (Gm (Spec R)).toGrp a y) :=
      (Gm.affineUnitsEquiv_naturality R a y).symm
    _ = _ := congrArg (Gm.affineUnitsEquiv R B)
      (DFunLike.congr_fun (D.affinePointsTarget_naturality χ.toMul a) q)

/-- The ground-field norm character obtained by transposing a homomorphism
from an extended group. -/
def weilNormPullback {C : GroupScheme (Spec (CommRingCat.of k))}
    (f : (GroupScheme.baseChange (baseMap k l)).obj C ⟶ D) (χ : rationalCharacters D) :
    rationalCharacters C :=
  characterRestrict (weilLiftHom k l D f)
    (Additive.ofMul (AffineWeil.normCharacter k l D χ.toMul))

theorem rationalCharacterEval_weilNormPullback {C : GroupScheme (Spec (CommRingCat.of k))}
    (f : (GroupScheme.baseChange (baseMap k l)).obj C ⟶ D) (χ : rationalCharacters D)
    (z : rationalPoints C) :
    rationalCharacterEval (weilNormPullback k l D f χ) z =
      Units.map (Algebra.norm k : l →* k)
        (rationalCharacterEval χ (rationalPoints.map f (rationalExtend k l C z))) := by
  rw [weilNormPullback, rationalCharacterEval_characterRestrict,
    rationalCharacterEval_weilNormCharacter, weilRationalPointsEquiv_weilLiftHom]

end Langlands.Geometry.Building
