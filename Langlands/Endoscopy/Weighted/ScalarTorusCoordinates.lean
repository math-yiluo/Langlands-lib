import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Rational.CoordinateCotangentWeights

/-! # Coordinates of toral tangents in a square of fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open GroupScheme GroupScheme.StarActionFiniteStage StableToralClassProof
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

section Tower

private theorem tower_inv_fst {B S K : Scheme.{u}} (b : S ⟶ B) (j : K ⟶ S)
    (T : CommGroupScheme B) (k : K ⟶ B) (h : j ≫ b = k) :
    (CommGroupScheme.groupHom (towerIsoOf b j T k h).inv).hom.hom.left ≫
      pullback.fst T.toGrp.X.hom k =
      pullback.fst (pullback.snd T.toGrp.X.hom b) j ≫ pullback.fst T.toGrp.X.hom b := by
  subst k
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b j T.toGrp

private theorem tower_hom_fst {B S K : Scheme.{u}} (b : S ⟶ B) (j : K ⟶ S)
    (T : CommGroupScheme B) (k : K ⟶ B) (h : j ≫ b = k) :
    (CommGroupScheme.groupHom (towerIsoOf b j T k h).hom).hom.hom.left ≫
      pullback.fst (pullback.snd T.toGrp.X.hom b) j ≫ pullback.fst T.toGrp.X.hom b =
      pullback.fst T.toGrp.X.hom k := by
  rw [← tower_inv_fst b j T k h, ← Category.assoc]
  have hi := congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom.left)
    (towerIsoOf b j T k h).hom_inv_id
  change (CommGroupScheme.groupHom (towerIsoOf b j T k h).hom).hom.hom.left ≫
    (CommGroupScheme.groupHom (towerIsoOf b j T k h).inv).hom.hom.left = 𝟙 _ at hi
  rw [hi, Category.id_comp]

private theorem tower_square {B S R K Z : Scheme.{u}}
    (b : R ⟶ B) (q : K ⟶ R) (s : S ⟶ B) (r : K ⟶ S)
    (T : CommGroupScheme B) (h : r ≫ s = q ≫ b)
    (x : Z ⟶ ((CommGroupScheme.baseChange q).obj
      ((CommGroupScheme.baseChange b).obj T)).X.left) :
    (((x ≫ (CommGroupScheme.groupHom (towerIso b q T).inv).hom.hom.left) ≫
      (CommGroupScheme.groupHom (towerIsoOf s r T (q ≫ b) h).hom).hom.hom.left) ≫
      pullback.fst (pullback.snd T.toGrp.X.hom s) r) ≫ pullback.fst T.toGrp.X.hom s =
    (x ≫ pullback.fst (pullback.snd T.toGrp.X.hom b) q) ≫ pullback.fst T.toGrp.X.hom b := by
  simp only [Category.assoc]
  rw [tower_hom_fst s r T (q ≫ b) h]
  have hi := tower_inv_fst b q T (q ≫ b) rfl
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans] at hi
  rw [hi]

private theorem tower_square_over {B S R K : Scheme.{u}}
    (b : R ⟶ B) (q : K ⟶ R) (s : S ⟶ B) (r : K ⟶ S)
    (T : CommGroupScheme B) (h : r ≫ s = q ≫ b) {Z : Over K}
    (x : Z ⟶ ((CommGroupScheme.baseChange q).obj
      ((CommGroupScheme.baseChange b).obj T)).toGrp.X) :
    (((x ≫ (CommGroupScheme.groupHom (towerIso b q T).inv).hom.hom) ≫
      (CommGroupScheme.groupHom (towerIsoOf s r T (q ≫ b) h).hom).hom.hom).left ≫
      pullback.fst (pullback.snd T.toGrp.X.hom s) r) ≫ pullback.fst T.toGrp.X.hom s =
    (x.left ≫ pullback.fst (pullback.snd T.toGrp.X.hom b) q) ≫ pullback.fst T.toGrp.X.hom b :=
  tower_square b q s r T h x.left

end Tower

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Evaluation of a geometric character on a coefficient Lie vector via
base change of the torus to the coefficient field. -/
def toralCoordinate (t : lieKernel T.toGrp K)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) : K :=
  coord ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm t) χ

namespace toralCoordinate

theorem ext (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    {t u : lieKernel T.toGrp K} (he : ∀ χ, toralCoordinate F K T t χ = toralCoordinate F K T u χ) :
    t = u :=
  (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm.injective (coord_injective h he)

theorem target {U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (t : lieKernel T.toGrp K)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)) :
    toralCoordinate F K U (Lie.targetMap (CommGroupScheme.groupHom f) K t) χ =
      toralCoordinate F K T t ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ χ) := by
  unfold toralCoordinate coord
  rw [Lie.characterValue_comp]
  congr 3
  apply (Lie.affineBaseChangeEquiv F K U.toGrp (DualNumber K)).injective
  change (Lie.kernelBaseChangeEquiv F K U.toGrp K
    ((Lie.kernelBaseChangeEquiv F K U.toGrp K).symm _)).val =
      Lie.affineBaseChangeEquiv F K U.toGrp (DualNumber K)
        (_ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom f)).hom.hom)
  rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_target]
  exact congrArg (fun z : lieKernel T.toGrp K => z.val ≫ (CommGroupScheme.groupHom f).hom.hom)
    ((Lie.kernelBaseChangeEquiv F K T.toGrp K).apply_symm_apply t).symm

variable (E L : Type u) [Field E] [Field L] [Algebra F E] [Algebra F L]
    [Algebra E L] [Algebra K L] [IsScalarTower F K L] [IsScalarTower F E L]

local notation "b" => algebraBaseMap F E
local notation "s" => algebraBaseMap F K
local notation "r" => algebraBaseMap K L
local notation "q" => algebraBaseMap E L
local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F E)) T
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T

omit [IsScalarTower F K L] [Algebra F L] in
private theorem double_left {A : Type u} [CommRing A]
    [Algebra F A] [Algebra K A] [Algebra L A] [IsScalarTower F K A] [IsScalarTower K L A]
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange r).obj TK).toGrp A) :
    (Lie.affineBaseChangeEquiv F K T.toGrp A
      (Lie.affineBaseChangeEquiv K L (TK).toGrp A x)).left =
      (x.left ≫ pullback.fst (pullback.snd T.toGrp.X.hom s) r) ≫ pullback.fst T.toGrp.X.hom s :=
  (Lie.affineBaseChangeEquiv_left F K T.toGrp A _).trans
    (congrArg (fun f => f ≫ pullback.fst T.toGrp.X.hom s)
      (Lie.affineBaseChangeEquiv_left K L (TK).toGrp A x))

omit [IsScalarTower F K L] [IsScalarTower F E L] [Algebra F L] in
private theorem point_tower {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [Algebra K A] [Algebra L A]
    [IsScalarTower F E A] [IsScalarTower F K A] [IsScalarTower E L A] [IsScalarTower K L A]
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange q).obj TE).toGrp A)
    (y : Lie.AffinePoints ((CommGroupScheme.baseChange r).obj TK).toGrp A)
    (hy : (y.left ≫ pullback.fst (pullback.snd T.toGrp.X.hom s) r) ≫ pullback.fst T.toGrp.X.hom s =
      (x.left ≫ pullback.fst (pullback.snd T.toGrp.X.hom b) q) ≫ pullback.fst T.toGrp.X.hom b) :
    Lie.affineBaseChangeEquiv K L (TK).toGrp A y =
      (Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F E T.toGrp A
          (Lie.affineBaseChangeEquiv E L (TE).toGrp A x)) := by
  refine (Lie.affineBaseChangeEquiv F K T.toGrp A).eq_symm_apply.mpr ?_
  exact Over.OverMorphism.ext ((double_left F K T L y).trans (hy.trans (double_left F E T L x).symm))

omit [IsScalarTower F K L] [IsScalarTower F E L] [Algebra F L] in
private theorem value_tower_aux {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [Algebra K A] [Algebra L A]
    [IsScalarTower F E A] [IsScalarTower F K A] [IsScalarTower E L A] [IsScalarTower K L A]
    {W : CommGroupScheme (Spec (CommRingCat.of L))}
    (f : (CommGroupScheme.baseChange q).obj TE ⟶ W)
    (g : W ⟶ (CommGroupScheme.baseChange r).obj TK)
    (χ : characterLattice TK)
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange q).obj TE).toGrp A)
    (hy : (((x ≫ (CommGroupScheme.groupHom f).hom.hom) ≫
      (CommGroupScheme.groupHom g).hom.hom).left ≫
      pullback.fst (pullback.snd T.toGrp.X.hom s) r) ≫ pullback.fst T.toGrp.X.hom s =
      (x.left ≫ pullback.fst (pullback.snd T.toGrp.X.hom b) q) ≫ pullback.fst T.toGrp.X.hom b) :
    Lie.characterValue (f ≫ g ≫ characterLattice.baseChange r TK χ) x =
      Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F E T.toGrp A
          (Lie.affineBaseChangeEquiv E L (TE).toGrp A x))) := by
  rw [Lie.characterValue_comp, Lie.characterValue_comp, Lie.characterValue_baseChange]
  exact congrArg (Lie.characterValue χ) (point_tower F K T E L x _ hy)

omit [IsScalarTower F K L] [IsScalarTower F E L] [Algebra F L] in
private theorem value_tower {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [Algebra K A] [Algebra L A]
    [IsScalarTower F E A] [IsScalarTower F K A] [IsScalarTower E L A] [IsScalarTower K L A]
    (h : r ≫ s = q ≫ b) (χ : characterLattice TK)
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange q).obj TE).toGrp A) :
    Lie.characterValue ((towerIso b q T).inv ≫ towerCharacterOf s r T (q ≫ b) h χ) x =
      Lie.characterValue χ ((Lie.affineBaseChangeEquiv F K T.toGrp A).symm
        (Lie.affineBaseChangeEquiv F E T.toGrp A
          (Lie.affineBaseChangeEquiv E L (TE).toGrp A x))) := by
  exact value_tower_aux F K T E L (towerIso b q T).inv
    (towerIsoOf s r T (q ≫ b) h).hom χ x (tower_square_over b q s r T h x)

/-- The tower transport of a weight and the scalar extension of its Lie vector
preserve evaluation up to the chosen coefficient embedding. -/
theorem tower (h : r ≫ s = q ≫ b) (χ : characterLattice TK) (t : lieKernel T.toGrp K) :
    toralCoordinate E L TE ((Lie.kernelBaseChangeEquiv F E T.toGrp L).symm
      (lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t))
      ((towerIso b q T).inv ≫ towerCharacterOf s r T (q ≫ b) h χ) =
      algebraMap K L (toralCoordinate F K T t χ) := by
  unfold toralCoordinate coord
  rw [value_tower]
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) (Algebra.ofId K L)
  have ht := congrArg Subtype.val ((Lie.kernelBaseChangeEquiv F E T.toGrp L).apply_symm_apply
    (lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t))
  let u := (Lie.kernelBaseChangeEquiv F E T.toGrp L).symm
    (lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t)
  have hu := congrArg Subtype.val ((Lie.kernelBaseChangeEquiv E L (TE).toGrp L).apply_symm_apply u)
  rw [Lie.kernelBaseChangeEquiv_val] at ht hu
  rw [hu, ht]
  have hv : (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber L)).symm
      (lieKernelMap T.toGrp (IsScalarTower.toAlgHom F K L) t).val =
      Lie.affineMap (TK).toGrp f ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm t).val := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber L)).injective
    rw [MulEquiv.apply_symm_apply]
    refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f
      ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm t).val).symm
    have hw := congrArg Subtype.val ((Lie.kernelBaseChangeEquiv F K T.toGrp K).apply_symm_apply t)
    rw [Lie.kernelBaseChangeEquiv_val] at hw
    rw [hw]
    rfl
  rw [hv, CoordinateWeights.characterValue_affineMap]
  rfl

end toralCoordinate
end Langlands.Endoscopy.Weighted
