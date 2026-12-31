import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorClassifyingPrestack

/-! # Equivariant families and morphisms of pulled back torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {S : Scheme.{u}} {G : GroupScheme S} (P Q : FppfTorsor G)
  {A W : Over S}

/-- The parameter of a point of a pullback. -/
def parameter (A : Over S) (Z : Over A.left) : (Over.map A.hom).obj Z ⟶ A :=
  Over.homMk Z.hom rfl

abbrev Fam (A : Over S) := FppfTorsor.Twist.Family P Q A

variable {P Q}

/-- Evaluate on the universal point of the pullback. -/
def familyMap (x : Fam P Q A) : (P.pullback A.hom).X ⟶ (Q.pullback A.hom).X :=
  (Q.pullbackPointsEquiv A.hom _).symm
    (x.val (parameter A _) (P.pullbackPointsEquiv A.hom _ (𝟙 _)))

lemma familyMap_eval (x : Fam P Q A) {Z : Over A.left} (p : Z ⟶ (P.pullback A.hom).X) :
    Q.pullbackPointsEquiv A.hom _ (p ≫ familyMap x) =
      x.val (parameter A Z) (P.pullbackPointsEquiv A.hom _ p) := by
  rw [Q.pullbackPointsEquiv_naturality, familyMap, Equiv.apply_symm_apply,
    x.naturality, ← P.pullbackPointsEquiv_naturality, Category.comp_id]
  exact congrArg (fun t => x.val t _) (Over.OverMorphism.ext (Over.w p))

/-- This map is equivariant and therefore invertible. -/
def familyArrow (x : Fam P Q A) : P.pullback A.hom ⟶ Q.pullback A.hom :=
  FppfTorsor.EquivariantMap.toHom (P := P.pullback A.hom) (Q := Q.pullback A.hom)
    ⟨familyMap x, by
      intro Z g p
      apply (Q.pullbackPointsEquiv A.hom Z).injective
      rw [familyMap_eval, Q.pullbackPointsEquiv_smul, familyMap_eval,
        P.pullbackPointsEquiv_smul, x.equivariant]⟩

/-- Lift a pair of points to the pullback. -/
def liftPoint (t : W ⟶ A) (p : W ⟶ P.X) : Over.mk t.left ⟶ (P.pullback A.hom).X :=
  Over.homMk (Limits.pullback.lift p.left t.left ((Over.w p).trans (Over.w t).symm))
    (Limits.pullback.lift_snd _ _ _)

@[reassoc (attr := simp)] lemma lift_fst (t : W ⟶ A) (p : W ⟶ P.X) :
    (liftPoint t p).left ≫ Limits.pullback.fst P.X.hom A.hom = p.left :=
  Limits.pullback.lift_fst _ _ _

@[reassoc] lemma snd_of_point {Z : Over A.left} (y : Z ⟶ (P.pullback A.hom).X) :
    y.left ≫ Limits.pullback.snd P.X.hom A.hom = Z.hom := Over.w y

lemma lift_natural {V : Over S} (i : V ⟶ W) (t : W ⟶ A) (p : W ⟶ P.X) :
    (liftPoint (i ≫ t) (i ≫ p)).left = i.left ≫ (liftPoint t p).left := by
  apply Limits.pullback.hom_ext
  · simp
  · exact (Over.w _).trans (by rw [Category.assoc, snd_of_point]; rfl)

/-- Project the image of a lifted point back to the original torsor. -/
def applyArrow (a : P.pullback A.hom ⟶ Q.pullback A.hom) (t : W ⟶ A) (p : W ⟶ P.X) :
    W ⟶ Q.X :=
  Over.homMk ((liftPoint t p).left ≫ a.iso.hom.left ≫ Limits.pullback.fst Q.X.hom A.hom)
    (by rw [Category.assoc, Category.assoc, Limits.pullback.condition,
            snd_of_point_assoc a.iso.hom, ← Category.assoc, Over.w]; exact Over.w t)

lemma applyArrow_eval (a : P.pullback A.hom ⟶ Q.pullback A.hom) (t : W ⟶ A) (p : W ⟶ P.X)
    (Z : Over A.left) (i : W ⟶ (Over.map A.hom).obj Z) (hi : i ≫ parameter A Z = t)
    (y : Z ⟶ (P.pullback A.hom).X) (hy : i ≫ P.pullbackPointsEquiv A.hom _ y = p) :
    applyArrow a t p = i ≫ Q.pullbackPointsEquiv A.hom _ (y ≫ a.iso.hom) := by
  subst t p
  have e : (liftPoint (i ≫ parameter A Z) (i ≫ P.pullbackPointsEquiv A.hom _ y)).left =
      i.left ≫ y.left := by
    apply Limits.pullback.hom_ext
    · simp
    · exact (Over.w _).trans (by rw [Category.assoc, snd_of_point y]; rfl)
  apply Over.OverMorphism.ext
  simp only [applyArrow, Over.homMk_left, e, Over.comp_left, FppfTorsor.pullbackPointsEquiv_left,
    Category.assoc]

lemma applyArrow_smul (a : P.pullback A.hom ⟶ Q.pullback A.hom) (t : W ⟶ A)
    (g : W ⟶ G.X) (p : W ⟶ P.X) : applyArrow a t (g • p) = g • applyArrow a t p := by
  let Z : Over A.left := Over.mk t.left
  let i : W ≅ (Over.map A.hom).obj Z := Over.isoMk (Iso.refl _) (by simp [Z])
  have hi : i.hom ≫ parameter A Z = t := Over.OverMorphism.ext (Category.id_comp _)
  let y := (P.pullbackPointsEquiv A.hom Z).symm (i.inv ≫ p)
  let m := (baseChangePointsEquiv A.hom G Z).symm (i.inv ≫ g)
  have hy : i.hom ≫ P.pullbackPointsEquiv A.hom Z y = p := by simp [y]
  have hm : i.hom ≫ baseChangePointsEquiv A.hom G Z m = g := by simp [m]
  rw [applyArrow_eval a t p Z i.hom hi y hy,
    applyArrow_eval a t (g • p) Z i.hom hi (m • y) (by
      rw [P.pullbackPointsEquiv_smul, ModObj.comp_smul, hm, hy]),
    a.equivariant, Q.pullbackPointsEquiv_smul, ModObj.comp_smul, hm]

/-- An arrow acts on points over every map into the parameter. -/
def arrowFamily (a : P.pullback A.hom ⟶ Q.pullback A.hom) : Fam P Q A where
  val t p := applyArrow a t p
  naturality i t p := by
    apply Over.OverMorphism.ext
    simp only [applyArrow, Over.comp_left, Over.homMk_left, lift_natural, Category.assoc]
  equivariant t g p := applyArrow_smul a t g p

/-- All isomorphisms in the pulled back groupoid are obtained uniquely. -/
def familyEquiv (P Q : FppfTorsor G) (A : Over S) : Fam P Q A ≃ (P.pullback A.hom ⟶ Q.pullback A.hom) where
  toFun := familyArrow
  invFun := arrowFamily
  left_inv x := by
    apply FppfTorsor.Twist.Family.ext
    funext W t p
    let Z : Over A.left := Over.mk t.left
    let i : W ≅ (Over.map A.hom).obj Z := Over.isoMk (Iso.refl _) (by simp [Z])
    have hi : i.hom ≫ parameter A Z = t := Over.OverMorphism.ext (Category.id_comp _)
    let y := (P.pullbackPointsEquiv A.hom Z).symm (i.inv ≫ p)
    have hy : i.hom ≫ P.pullbackPointsEquiv A.hom Z y = p := by simp [y]
    change applyArrow (familyArrow x) t p = _
    rw [applyArrow_eval _ t p Z i.hom hi y hy]
    change i.hom ≫ Q.pullbackPointsEquiv A.hom Z (y ≫ familyMap x) = _
    rw [familyMap_eval, x.naturality, hi, hy]
  right_inv a := by
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply (Q.pullbackPointsEquiv A.hom _).injective
    change Q.pullbackPointsEquiv A.hom _ (familyMap (arrowFamily a)) = _
    rw [familyMap, Equiv.apply_symm_apply]
    change applyArrow a _ _ = _
    rw [applyArrow_eval a _ _ _ (𝟙 _) (Category.id_comp _) (𝟙 _) (Category.id_comp _),
      Category.id_comp, Category.id_comp]

/-- First projection of an arrow on the pullback. -/
@[reassoc] lemma familyMap_projection (x : Fam P Q A) :
    (familyMap x).left ≫ Limits.pullback.fst Q.X.hom A.hom =
      (x.val (parameter A _) (P.pullbackPointsEquiv A.hom _ (𝟙 _))).left := by
  change (Q.pullbackPointsEquiv A.hom _ (familyMap x)).left = _
  rw [familyMap, Equiv.apply_symm_apply]

/-- Compatibility with a refinement of the parameter, expressed on total spaces. -/
lemma familyMap_refine {V : Over S} (i : V ⟶ A) (x : Fam P Q A)
    (j : (P.pullback V.hom).X.left ⟶ (P.pullback A.hom).X.left)
    (hf : j ≫ Limits.pullback.fst P.X.hom A.hom = Limits.pullback.fst P.X.hom V.hom)
    (hs : j ≫ (P.pullback A.hom).X.hom = (P.pullback V.hom).X.hom ≫ i.left) :
    (familyMap (x.restrict i)).left ≫ Limits.pullback.fst Q.X.hom V.hom =
      j ≫ (familyMap x).left ≫ Limits.pullback.fst Q.X.hom A.hom := by
  let k : (Over.map V.hom).obj (P.pullback V.hom).X ⟶ (Over.map A.hom).obj (P.pullback A.hom).X :=
    Over.homMk j (by
      change j ≫ (P.pullback A.hom).X.hom ≫ A.hom = (P.pullback V.hom).X.hom ≫ V.hom
      rw [← Category.assoc, hs, Category.assoc, Over.w])
  have e : k ≫ parameter A _ = parameter V _ ≫ i := Over.OverMorphism.ext hs
  have p : k ≫ P.pullbackPointsEquiv A.hom _ (𝟙 _) = P.pullbackPointsEquiv V.hom _ (𝟙 _) := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, FppfTorsor.pullbackPointsEquiv_left, Over.id_left,
      Category.id_comp] using (show k.left ≫ Limits.pullback.fst P.X.hom A.hom = _ from hf)
  rw [familyMap_projection, familyMap_projection]
  have h := x.naturality k (parameter A _) (P.pullbackPointsEquiv A.hom _ (𝟙 _))
  rw [e, p] at h
  exact congrArg (fun z => z.left) h.symm

end Langlands.Ngo.Hitchin.BunDiagonal
