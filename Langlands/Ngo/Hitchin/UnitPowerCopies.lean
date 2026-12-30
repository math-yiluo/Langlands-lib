import Langlands.Ngo.Hitchin.GroupPowers
import Langlands.Ngo.Hitchin.UnitPowerBunAtlas

/-! # Finite powers by taking disjoint copies of a cover -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.UnitPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X Z : Scheme.{u}} (p : Z ⟶ X)

abbrev copies (n : ℕ) := Sigma.desc (fun _ : Fin n => p)

lemma finite_copies [IsFinite p] (n : ℕ) : IsFinite (copies p n) := by
  induction n with
  | zero =>
    have : IsEmpty ↥(∐ fun _ : Fin 0 => Z : Scheme.{u}) := isInitial_iff_isEmpty.mp
      ⟨isColimitEquivIsInitialOfIsEmpty Scheme _ (coproductIsCoproduct (fun _ : Fin 0 => Z))⟩
    infer_instance
  | succ n ih =>
    let f := fun _ : Fin (n + 1) => Z
    let e := (coproductIsCoproduct f).coconePointUniqueUpToIso
      (extendCofanIsColimit f (coproductIsCoproduct _) (coprodIsCoprod _ _))
    have he : copies p (n+1) = e.hom ≫ coprod.desc p (copies p n) := by
      apply Sigma.hom_ext
      intro i
      have hi := (coproductIsCoproduct f).comp_coconePointUniqueUpToIso_hom
        (extendCofanIsColimit f (coproductIsCoproduct _) (coprodIsCoprod _ _)) ⟨i⟩
      change Sigma.ι f i ≫ e.hom = _ at hi
      rw [← Category.assoc, hi]
      cases i using Fin.cases <;> simp [copies, extendCofan, f]
    rw [he]
    infer_instance

variable (n : ℕ) (T : Over X)

/-- The inclusion of one copy after pulling back by `T`. -/
def incl (i : Fin n) : pullback T.hom p ⟶ pullback T.hom (copies p n) :=
  pullback.lift (pullback.fst T.hom p)
    (pullback.snd T.hom p ≫ Sigma.ι (fun _ : Fin n => Z) i)
    (by simp [copies, pullback.condition])

def testCofan : Cofan (fun _ : Fin n => pullback T.hom p) :=
  Cofan.mk _ (incl p n T)

/-- The inclusions still give a coproduct on every test. -/
def testColimit : IsColimit (testCofan p n T) := by
  let c := Cofan.mk _ (Sigma.ι (fun _ : Fin n => Z))
  have hu : IsUniversalColimit c :=
    FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct _)
  apply Classical.choice
  exact hu.nonempty_isColimit_of_isPullback_left (fun _ => p) (copies p n) T.hom
    (fun _ => pullback.fst T.hom p) (fun _ => pullback.snd T.hom p)
    (fun _ => IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (testCofan p n T) (Iso.refl _) (fun i => by simp [c, copies])
    (fun i => by simp [testCofan, incl]) (fun i => by simp [testCofan, incl, c])

private def homCopies (Y : Scheme.{u}) :
    (pullback T.hom (copies p n) ⟶ Y) ≃ (Fin n → (pullback T.hom p ⟶ Y)) where
  toFun x i := incl p n T i ≫ x
  invFun x := Cofan.IsColimit.desc (testColimit p n T) x
  left_inv x := by
    apply Cofan.IsColimit.hom_ext (testColimit p n T)
    intro i
    exact Cofan.IsColimit.fac (testColimit p n T) _ i
  right_inv x := funext fun i => Cofan.IsColimit.fac (testColimit p n T) x i

/-- An invertible function on the disjoint union is specified componentwise. -/
def unitsCopies : Γ(pullback T.hom (copies p n), ⊤)ˣ ≃* (Fin n → Γ(pullback T.hom p, ⊤)ˣ) :=
  { (Gm.unitsHomEquiv _).symm.trans ((homCopies p n T (Spec Gm.laurentRing)).trans
      (Equiv.arrowCongr (Equiv.refl _) (Gm.unitsHomEquiv _))) with
    map_mul' := by
      intro x y
      funext i
      change Gm.unitsHomEquiv _ (incl p n T i ≫ (Gm.unitsHomEquiv _).symm (x * y)) =
        Gm.unitsHomEquiv _ (incl p n T i ≫ (Gm.unitsHomEquiv _).symm x) *
        Gm.unitsHomEquiv _ (incl p n T i ≫ (Gm.unitsHomEquiv _).symm y)
      simp only [Gm.unitsHomEquiv_comp, Equiv.apply_symm_apply, map_mul] }

lemma unitsCopies_apply (x : Γ(pullback T.hom (copies p n), ⊤)ˣ) (i : Fin n) :
    unitsCopies p n T x i = Units.map (incl p n T i).appTop.hom.toMonoidHom x := by
  change Gm.unitsHomEquiv _ (incl p n T i ≫ (Gm.unitsHomEquiv _).symm x) = _
  rw [Gm.unitsHomEquiv_comp, Equiv.apply_symm_apply]

lemma incl_natural {T T' : Over X} (a : T' ⟶ T) (i : Fin n) :
    incl p n T' i ≫ ((Over.pullback (copies p n)).map a).left =
      ((Over.pullback p).map a).left ≫ incl p n T i := by
  apply pullback.hom_ext <;>
    simp only [incl, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_fst_assoc]

lemma unitsCopies_natural {T T' : Over X} (a : T' ⟶ T)
    (x : Γ(pullback T.hom (copies p n), ⊤)ˣ) (i : Fin n) :
    unitsCopies p n T' (Units.map ((Over.pullback (copies p n)).map a).left.appTop.hom.toMonoidHom x) i =
      Units.map ((Over.pullback p).map a).left.appTop.hom.toMonoidHom (unitsCopies p n T x i) := by
  rw [unitsCopies_apply, unitsCopies_apply]
  apply Units.ext
  exact congrArg (fun f => f.appTop.hom x.val) (incl_natural p n a i)

variable {J K : CommGroupScheme X} {I : Type v} [Fintype I]
  (C : PowerCoordinates J K I)

/-- Use the canonical product to choose coordinates on the points of `K`. -/
def toPower : K.X ≅ (PowerCoordinates.power J I).X :=
  let e := C.iso (PowerCoordinates.canonical J I)
  { hom := (CommGroupScheme.groupHom e.hom).hom.hom
    inv := (CommGroupScheme.groupHom e.inv).hom.hom
    hom_inv_id := congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) e.hom_inv_id
    inv_hom_id := congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) e.inv_hom_id }

variable {p} (E : UnitRestriction p J)

private def onPoints (T : Over X) :
    (T ⟶ K.X) ≃* (T ⟶ (PowerCoordinates.power J I).X) :=
  { Iso.homCongr (Iso.refl _) (toPower C) with
    map_mul' := by
      intro x y
      change 𝟙 T ≫ (x * y) ≫ (toPower C).hom =
        (𝟙 T ≫ x ≫ (toPower C).hom) * (𝟙 T ≫ y ≫ (toPower C).hom)
      simp only [Category.id_comp]
      exact MonObj.mul_comp x y (CommGroupScheme.groupHom
        (C.iso (PowerCoordinates.canonical J I)).hom).hom.hom }

private def enumerate (I : Type v) [Fintype I] : Shrink.{u} I ≃ Fin (Fintype.card I) :=
  (equivShrink.{u} I).symm.trans (Fintype.equivFin I)

def components (T : Over X) :
    (T ⟶ K.X) ≃* (Fin (Fintype.card I) → Γ(pullback T.hom p, ⊤)ˣ) :=
  ((onPoints C T).trans (piPointsEquiv (fun _ : Shrink.{u} I => J.toGrp) T)).trans
    (MulEquiv.arrowCongr (enumerate I) (E.points T))

lemma components_natural {T T' : Over X} (a : T' ⟶ T) (x : T ⟶ K.X)
    (i : Fin (Fintype.card I)) :
    components C E T' (a ≫ x) i =
      Units.map ((Over.pullback p).map a).left.appTop.hom.toMonoidHom (components C E T x i) := by
  let q := (Pi.π (fun _ : Shrink.{u} I => J.toGrp) ((enumerate.{u} I).symm i)).hom.hom
  change E.points T' ((𝟙 T' ≫ (a ≫ x) ≫ (toPower C).hom) ≫ q) =
    Units.map _ (E.points T ((𝟙 T ≫ x ≫ (toPower C).hom) ≫ q))
  simp only [Category.id_comp, Category.assoc]
  exact E.natural a _

/-- The power represents the units on the finite disjoint union of copies. -/
def restriction : UnitRestriction (copies p (Fintype.card I)) K where
  points T := (components C E T).trans (unitsCopies p _ T).symm
  natural := by
    intro T T' a x
    apply (unitsCopies p _ T').injective
    funext i
    rw [unitsCopies_natural]
    refine (congrFun ((unitsCopies p _ T').apply_symm_apply
      (components C E T' (a ≫ x))) i).trans ((components_natural C E a x i).trans ?_)
    exact congrArg (Units.map ((Over.pullback p).map a).left.appTop.hom.toMonoidHom)
      (congrFun ((unitsCopies p _ T).apply_symm_apply (components C E T x)) i).symm

end Langlands.Ngo.Hitchin.UnitPower
