import Langlands.Endoscopy.Weighted.ScalarTorusCoordinates
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Torus.TowerTransitivity

/-! # Toral vectors after enlarging the splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.StarActionFiniteStage StableToralClassProof
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section Tower

variable (F K L : Type u) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [Algebra K L] [IsScalarTower F K L] (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T

/-- The tower isomorphism `T_L ≅ (T_K)_L` does not change the underlying point of `T`. -/
theorem tower_point {A : Type u} [CommRing A] [Algebra F A] [Algebra K A] [Algebra L A]
    [IsScalarTower F K A] [IsScalarTower K L A] [IsScalarTower F L A]
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp A) :
    Lie.affineBaseChangeEquiv K L (TK).toGrp A
      (x ≫ (CommGroupScheme.groupHom (towerIsoOf (algebraBaseMap F K) (algebraBaseMap K L) T
        (algebraBaseMap F L) (algebraBaseMap_comp_algebraBaseMap F K L)).hom).hom.hom) =
      (Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F L T.toGrp A x) := by
  refine (Lie.affineBaseChangeEquiv F K T.toGrp A).eq_symm_apply.mpr ?_
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Lie.affineBaseChangeEquiv_left,
    Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (fun f => x.left ≫ f) (towerIsoOf_hom_left_fst _ _ T _ _)

local notation "TL" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) T

omit [IsScalarTower F K L] in
private theorem characterValue_tower_aux {A : Type u} [CommRing A] [Algebra F A] [Algebra K A]
    [Algebra L A] [IsScalarTower F K A] [IsScalarTower K L A] [IsScalarTower F L A]
    (g : TL ⟶ (CommGroupScheme.baseChange (algebraBaseMap K L)).obj TK)
    (χ : characterLattice TK) (x : Lie.AffinePoints (TL).toGrp A)
    (hy : Lie.affineBaseChangeEquiv K L (TK).toGrp A (x ≫ (CommGroupScheme.groupHom g).hom.hom) =
      (Lie.affineBaseChangeEquiv F K T.toGrp A).symm (Lie.affineBaseChangeEquiv F L T.toGrp A x)) :
    Lie.characterValue (g ≫ characterLattice.baseChange (algebraBaseMap K L) TK χ) x =
      Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F L T.toGrp A x)) := by
  rw [Lie.characterValue_comp, Lie.characterValue_baseChange]
  exact congrArg (Lie.characterValue χ) hy

/-- The character extended along the tower takes, at a point over `L`, the
value of the original character at the corresponding point of `T_K`. -/
theorem characterValue_tower {A : Type u} [CommRing A] [Algebra F A] [Algebra K A]
    [Algebra L A] [IsScalarTower F K A] [IsScalarTower K L A] [IsScalarTower F L A]
    (χ : characterLattice TK) (x : Lie.AffinePoints (TL).toGrp A) :
    Lie.characterValue (towerCharacterOf (algebraBaseMap F K) (algebraBaseMap K L) T
      (algebraBaseMap F L) (algebraBaseMap_comp_algebraBaseMap F K L) χ) x =
      Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F L T.toGrp A x)) :=
  characterValue_tower_aux F K L T _ χ x (tower_point F K L T x)

/-- Extending a toral Lie vector from `K` to `L` and the character along the
tower preserves its coordinate. -/
theorem toralCoordinate_tower (χ : characterLattice TK) (t : lieKernel T.toGrp K) :
    toralCoordinate F L T (lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t)
      (towerCharacterOf (algebraBaseMap F K) (algebraBaseMap K L) T
        (algebraBaseMap F L) (algebraBaseMap_comp_algebraBaseMap F K L) χ) =
      algebraMap K L (toralCoordinate F K T t χ) := by
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) (Algebra.ofId K L)
  let v := lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t
  let w := (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm t
  have ht : Lie.affineBaseChangeEquiv F L T.toGrp (DualNumber L)
      ((Lie.kernelBaseChangeEquiv F L T.toGrp L).symm v).val = v.val :=
    congrArg Subtype.val ((Lie.kernelBaseChangeEquiv F L T.toGrp L).apply_symm_apply v)
  have hv : (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber L)).symm v.val =
      Lie.affineMap (TK).toGrp f w.val := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber L)).injective
    rw [MulEquiv.apply_symm_apply]
    refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f w.val).symm
    have hw : Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber K) w.val = t.val :=
      congrArg Subtype.val ((Lie.kernelBaseChangeEquiv F K T.toGrp K).apply_symm_apply t)
    rw [hw]
    rfl
  have h1 := characterValue_tower F K L T χ ((Lie.kernelBaseChangeEquiv F L T.toGrp L).symm v).val
  rw [ht, hv, CoordinateWeights.characterValue_affineMap] at h1
  exact (congrArg (fun z : (DualNumber L)ˣ => (z : DualNumber L).snd) h1).trans rfl

end Tower

end Langlands.Endoscopy.Weighted.SplittingFieldLift
