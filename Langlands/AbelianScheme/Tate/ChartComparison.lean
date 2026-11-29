import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement

/-! # Rational Tate maps across a base-change square -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AbelianScheme.Tate

variable {S Q : Scheme.{u}} (B : AbelianScheme S) (P : ℕ → Prop)

/-- Change the presentation of a Tate module along equality of the test map. -/
def rationalTestEq {s t : Q ⟶ S} (e : s = t) :
    Rational B (Over.mk s) P ≃ Rational B (Over.mk t) P := by
  subst t
  exact Equiv.refl _

@[simp] theorem rationalTestEq_refl {s : Q ⟶ S} (x : Rational B (Over.mk s) P) :
    rationalTestEq B P rfl x = x := rfl

/-- Equality comparisons retain the composite equality. -/
theorem rationalTestEq_trans {s t w : Q ⟶ S} (h : s = t) (k : t = w)
    (x : Rational B (Over.mk s) P) :
    rationalTestEq B P k (rationalTestEq B P h x) = rationalTestEq B P (h.trans k) x := by
  subst t w
  rfl

/-- Restriction by the identity on the test scheme is equality transport. -/
theorem rationalTestRestrict_eq {s t : Q ⟶ S} (e : s = t) (k : Over.mk t ⟶ Over.mk s)
    (hk : k.left = 𝟙 Q) (x : Rational B (Over.mk s) P) :
    rationalTestRestrict B P k x = rationalTestEq B P e x := by
  subst t
  have he : k = 𝟙 (Over.mk s) := Over.OverMorphism.ext hk
  subst k
  exact DFunLike.congr_fun (GroupScheme.Tate.rationalTestRestrict_id B.toGrp P) x

variable {V Z : Scheme.{u}}

/-- Sequential base change on a test agrees with the comparison for the
composite after associating the point morphism. -/
theorem rationalBaseChange_comp_point (f : V ⟶ S) (a : Z ⟶ V) (z : Q ⟶ Z)
    (x : Rational ((baseChange a).obj ((baseChange f).obj B)) (Over.mk z) P) :
    rationalTestEq B P (Category.assoc z a f)
      (rationalBaseChange f B (Over.mk (z ≫ a)) P
        (rationalBaseChange a ((baseChange f).obj B) (Over.mk z) P x)) =
      rationalBaseChange (a ≫ f) B (Over.mk z) P
        (rationalMap (Over.mk z) P (baseChangeCompIso f a B).inv x) := by
  let T : Over Z := Over.mk z
  let w := rationalBaseChange (a ≫ f) B T P (rationalMap T P (baseChangeCompIso f a B).inv x)
  let m : Over.mk ((z ≫ a) ≫ f) ⟶ Over.mk (z ≫ a ≫ f) := (Over.mapComp a f).inv.app T
  have hm : m.left = 𝟙 Q := Over.mapComp_inv_app_left a f T
  have hc : rationalBaseChange f B (Over.mk (z ≫ a)) P
      (rationalBaseChange a ((baseChange f).obj B) T P x) = rationalTestRestrict B P m w :=
    GroupScheme.Tate.rationalBaseChange_base_comp B.toGrp f a T P x
  rw [hc, rationalTestRestrict_eq B P (Category.assoc z a f).symm m hm,
    rationalTestEq_trans, rationalTestEq_refl]

/-- Equality of two base maps transports rational base change through the
canonical isomorphism of the pulled-back abelian schemes. -/
theorem rationalBaseChange_congr_point {d e : Z ⟶ S} (he : d = e) (z : Q ⟶ Z)
    (x : Rational ((baseChange d).obj B) (Over.mk z) P) :
    rationalTestEq B P (congrArg (z ≫ ·) he) (rationalBaseChange d B (Over.mk z) P x) =
      rationalBaseChange e B (Over.mk z) P
        (rationalMap (Over.mk z) P (eqToHom (congrArg (fun q => (baseChange q).obj B) he)) x) := by
  subst e
  simp only [rationalTestEq_refl, eqToHom_refl, rationalMap_id, LinearMap.id_apply]

private theorem rationalBaseChange_chart_comp (f : V ⟶ S) (a : Z ⟶ V) (z : Q ⟶ Z)
    {A : AbelianScheme V} (k : A ⟶ (baseChange f).obj B)
    (x : Rational ((baseChange a).obj A) (Over.mk z) P) :
    rationalTestEq B P (Category.assoc z a f)
      (rationalBaseChange f B (Over.mk (z ≫ a)) P
        (rationalMap (Over.mk (z ≫ a)) P k (rationalBaseChange a A (Over.mk z) P x))) =
      rationalBaseChange (a ≫ f) B (Over.mk z) P
        (rationalMap (Over.mk z) P ((baseChange a).map k ≫ (baseChangeCompIso f a B).inv) x) := by
  have he : rationalBaseChange a ((baseChange f).obj B) (Over.mk z) P
      (rationalMap (Over.mk z) P ((baseChange a).map k) x) =
      rationalMap (Over.mk (z ≫ a)) P k (rationalBaseChange a A (Over.mk z) P x) :=
    rationalBaseChange_map a (Over.mk z) P k x
  rw [← he, rationalBaseChange_comp_point, rationalMap_comp, LinearMap.comp_apply]

set_option maxHeartbeats 1800000 in
/-- Integral chart comparisons that satisfy the base-change square induce
compatible rational Tate maps at every point of the common test. -/
theorem rationalBaseChange_chart_square {W : Scheme.{u}} (f : V ⟶ S) (g : W ⟶ S)
    (a : Z ⟶ V) (b : Z ⟶ W) (he : a ≫ f = b ≫ g) (z : Q ⟶ Z)
    {A : AbelianScheme V} {A' : AbelianScheme W}
    (i : (baseChange f).obj B ≅ A) (j : (baseChange g).obj B ≅ A')
    (u : (baseChange a).obj A ≅ (baseChange b).obj A')
    (hu : (baseChange a).mapIso i ≪≫ u = baseChangeSquareIso f g a b he B ≪≫ (baseChange b).mapIso j)
    (x : Rational ((baseChange a).obj A) (Over.mk z) P) :
    rationalTestEq B P ((Category.assoc z a f).trans
      ((congrArg (z ≫ ·) he).trans (Category.assoc z b g).symm))
      (rationalBaseChange f B (Over.mk (z ≫ a)) P
        (rationalMap (Over.mk (z ≫ a)) P i.inv (rationalBaseChange a A (Over.mk z) P x))) =
      rationalBaseChange g B (Over.mk (z ≫ b)) P
        (rationalMap (Over.mk (z ≫ b)) P j.inv
          (rationalBaseChange b A' (Over.mk z) P (rationalMap (Over.mk z) P u.hom x))) := by
  let I := (baseChange a).mapIso i
  let J := (baseChange b).mapIso j
  let C := baseChangeCompIso f a B
  let C' := baseChangeCompIso g b B
  let hB := congrArg (fun q => (baseChange q).obj B) he
  let ht := congrArg (z ≫ ·) he
  have hsq : I.hom ≫ u.hom = C.inv ≫ eqToHom hB ≫ C'.hom ≫ J.hom := by
    have h := congrArg Iso.hom hu
    simpa only [Iso.trans_hom, baseChangeSquareIso, Iso.symm_hom, eqToIso.hom, Category.assoc, I, J, C, C'] using h
  have hk : I.inv ≫ C.inv ≫ eqToHom hB = u.hom ≫ J.inv ≫ C'.inv := by
    calc
      _ = I.inv ≫ (C.inv ≫ eqToHom hB ≫ C'.hom ≫ J.hom) ≫ J.inv ≫ C'.inv := by simp
      _ = I.inv ≫ (I.hom ≫ u.hom) ≫ J.inv ≫ C'.inv := by rw [hsq]
      _ = _ := by simp
  have hm : rationalMap (Over.mk z) P (eqToHom hB)
      (rationalMap (Over.mk z) P (I.inv ≫ C.inv) x) =
        rationalMap (Over.mk z) P (J.inv ≫ C'.inv) (rationalMap (Over.mk z) P u.hom x) := by
    simp only [← LinearMap.comp_apply, ← rationalMap_comp, Category.assoc]
    exact congrArg (fun k => rationalMap (Over.mk z) P k x) hk
  apply (rationalTestEq B P (Category.assoc z b g)).injective
  rw [rationalTestEq_trans]
  change rationalTestEq B P ((Category.assoc z a f).trans ht) _ = _
  rw [← rationalTestEq_trans B P (Category.assoc z a f) ht, rationalBaseChange_chart_comp,
    rationalBaseChange_congr_point B P he z]
  rw [rationalBaseChange_chart_comp]
  exact congrArg (rationalBaseChange (b ≫ g) B (Over.mk z) P) hm

end Langlands.AbelianScheme.Tate
