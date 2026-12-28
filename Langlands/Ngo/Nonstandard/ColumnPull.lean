import Langlands.Ngo.Nonstandard.ColumnShift

/-! # Pulling the shifted support columns to a local base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {x : X} {y : Y} {A C : Db ℓ X}
    {B P : ℤ → Heart ℓ X} {K : ℤ → Heart ℓ Y} {n : ℤ}

/-- Ordinary cohomology evaluated after a shift agrees with the convention
for the homogeneous cells, including the transport to the requested degree. -/
theorem capColumnShift_eq (x : X) (D : Db ℓ X) (t m l : ℤ) (h : t + m = l) :
    (capColumnShift ℓ x t m l h).app D = stalkShiftIso ℓ X D x t m ≪≫
      eqToIso (congrArg (fun d => (stalk ℓ X x d).obj D) h) := by
  subst l
  rw [eqToIso_refl, Iso.trans_refl]
  apply Iso.ext
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ X)
  let a := (H m).map ((I.commShiftIso t).hom.app D)
  let b := ((H 0).shiftIso t m (t + m) rfl).hom.app D.obj
  change (fiber ℓ X x).map (𝟙 _ ≫ a ≫ 𝟙 _ ≫ b) = (fiber ℓ X x).map (a ≫ b)
  rw [Category.id_comp, Category.id_comp]

variable (c : Retract C A) (s : ∀ i, Retract (B i) (P i))
    (a : ∀ i, (P i).obj⟦-i⟧ ⟶ C) (b : ∀ i, C ⟶ (P i).obj⟦-i⟧)

/-- The support column inside the ambient complex, before pullback. -/
def supportColumnIn (i : ℤ) : (B i).obj⟦-i⟧ ⟶ A :=
  (s i).i.hom⟦-i⟧' ≫ a i ≫ c.i

/-- The support column projection, before pullback. -/
def supportColumnOut (i : ℤ) : A ⟶ (B i).obj⟦-i⟧ :=
  (c.r ≫ b i) ≫ (s i).r.hom⟦-i⟧'

theorem capCellIn_eq (x : X) (j i : ℤ) (z : rowCell ℓ B x j i) :
    capCellIn c s a x j i z = (stalk ℓ X x (i - j)).map (supportColumnIn c s a i)
      ((capColumnShift ℓ x (-i) (i - j) (-j) (by omega)).inv.app (B i).obj z) := by
  let t := capColumnShift ℓ x (-i) (i - j) (-j) (by omega)
  have r : (cellShift ℓ P x j i (i - j) rfl) = (t.app (P i).obj).toLinearEquiv := by
    dsimp only [t]
    rw [capColumnShift_eq]
    rfl
  rw [capCellIn, r, supportColumnIn, Functor.map_comp _ _ (a i ≫ c.i)]
  have e := ConcreteCategory.congr_hom (t.inv.naturality (s i).i.hom) z
  exact congrArg ((stalk ℓ X x (i - j)).map (a i ≫ c.i)) e

theorem capCellOut_eq (x : X) (j i m : ℤ) (h : i - j = m) (z : stalkSpace ℓ A x m) :
    capCellOut c s b x j i m h z =
      (capColumnShift ℓ x (-i) m (-j) (by omega)).hom.app (B i).obj
        ((stalk ℓ X x m).map (supportColumnOut c s b i) z) := by
  let t := capColumnShift ℓ x (-i) m (-j) (by omega)
  have r : cellShift ℓ P x j i m h = (t.app (P i).obj).toLinearEquiv := by
    dsimp only [t]
    rw [capColumnShift_eq]
    rfl
  rw [capCellOut, r, supportColumnOut, Functor.map_comp _ (c.r ≫ b i) _]
  exact (ConcreteCategory.congr_hom (t.hom.naturality (s i).r.hom)
    ((stalk ℓ X x m).map (c.r ≫ b i) z)).symm

variable (g : Y ⟶ X)
    (δ : ∀ i, (K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)

/-- The shifted inclusion on the local base. -/
def pullColumnIn (i : ℤ) : (K i).obj⟦n - i⟧ ⟶ (pull ℓ g).obj A :=
  (δ i).hom ≫ (pull ℓ g).map (supportColumnIn c s a i)

/-- The shifted projection on the local base. -/
def pullColumnOut (i : ℤ) : (pull ℓ g).obj A ⟶ (K i).obj⟦n - i⟧ :=
  (pull ℓ g).map (supportColumnOut c s b i) ≫ (δ i).inv

/-- A local perverse stalk in degree `-j + n` identifies with the original
one in degree `-j` through their common total degree. -/
def pullColumnIso (j i : ℤ) :
    (heartStalk ℓ y (-j + n)).obj (K i) ≅ (heartStalk ℓ x (-j)).obj (B i) :=
  let m := i - j
  ((capColumnShift ℓ y (n - i) m (-j + n) (by dsimp [m]; omega)).app (K i).obj).symm ≪≫
    (stalk ℓ Y y m).mapIso (δ i) ≪≫ ((compareStalk ℓ g θ m).app ((B i).obj⟦-i⟧)).symm ≪≫
      (capColumnShift ℓ x (-i) m (-j) (by dsimp [m]; omega)).app (B i).obj

private theorem in_square {D E F G H I J : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (r : D ≅ E) (d : D ≅ F) (u : G ≅ F) (v : G ≅ H) (w : I ≅ J)
    (a : G ⟶ I) (b : F ⟶ J) (nat : a ≫ w.hom = u.hom ≫ b) :
    (r.symm ≪≫ d ≪≫ u.symm ≪≫ v).hom ≫ v.inv ≫ a ≫ w.hom =
      r.inv ≫ d.hom ≫ b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    nat, Iso.inv_hom_id_assoc]

private theorem out_square {D E F G H I J : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (r : D ≅ E) (d : D ≅ F) (u : G ≅ F) (v : G ≅ H) (w : I ≅ J)
    (a : I ⟶ G) (b : J ⟶ F) (nat : b ≫ u.inv = w.inv ≫ a) :
    w.inv ≫ a ≫ v.hom = b ≫ d.inv ≫ r.hom ≫ (r.symm ≪≫ d ≪≫ u.symm ≪≫ v).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← nat, Category.assoc]

theorem pullColumnIn_apply (j i : ℤ) (z : (heartStalk ℓ y (-j + n)).obj (K i)) :
    (compareStalk ℓ g θ (i - j)).hom.app A
      (capCellIn c s a x j i ((pullColumnIso g δ θ j i).hom z)) =
    (stalk ℓ Y y (i - j)).map (pullColumnIn c s a g δ i)
      ((capColumnShift ℓ y (n - i) (i - j) (-j + n) (by omega)).inv.app (K i).obj z) := by
  rw [capCellIn_eq, pullColumnIn, Functor.map_comp]
  let e := compareStalk ℓ g θ (i - j)
  exact ConcreteCategory.congr_hom (in_square
    ((capColumnShift ℓ y (n - i) (i - j) (-j + n) (by omega)).app (K i).obj)
    ((stalk ℓ Y y (i - j)).mapIso (δ i)) (e.app ((B i).obj⟦-i⟧))
    ((capColumnShift ℓ x (-i) (i - j) (-j) (by omega)).app (B i).obj) (e.app A)
    _ _ (e.hom.naturality (supportColumnIn c s a i))) z

theorem pullColumnOut_apply (j i m : ℤ) (h : i - j = m)
    (z : (stalk ℓ Y y m).obj ((pull ℓ g).obj A)) :
    capCellOut c s b x j i m h ((compareStalk ℓ g θ m).inv.app A z) =
      (pullColumnIso g δ θ j i).hom
        ((capColumnShift ℓ y (n - i) m (-j + n) (by omega)).hom.app (K i).obj
          ((stalk ℓ Y y m).map (pullColumnOut c s b g δ i) z)) := by
  subst m
  rw [capCellOut_eq, pullColumnOut, Functor.map_comp]
  let e := compareStalk ℓ g θ (i - j)
  exact ConcreteCategory.congr_hom (out_square
    ((capColumnShift ℓ y (n - i) (i - j) (-j + n) (by omega)).app (K i).obj)
    ((stalk ℓ Y y (i - j)).mapIso (δ i)) (e.app ((B i).obj⟦-i⟧))
    ((capColumnShift ℓ x (-i) (i - j) (-j) (by omega)).app (B i).obj) (e.app A)
    _ _ (e.inv.naturality (supportColumnOut c s b i))) z

end Langlands.Ngo.Nonstandard
