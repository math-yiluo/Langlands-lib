import Langlands.Ngo.Nonstandard.CapPullComposite
import Langlands.Ngo.Nonstandard.FieldGermIso
import Langlands.Ngo.Nonstandard.CapPullGerms

/-! # Fibre comparison for cap operators at a geometric lift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard.capSections
open Geometry.Perverse Langlands.AlgebraicGeometry

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

section Evaluation
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
local notation "T" => Spec (CommRingCat.of Ω)

private def liftValue (t : T ⟶ B) (N : Modules ℓ B)
    (V : B.ProEt) (b : Over.mk t ⟶ (ProEt.forget B).obj V) (m : N.X.obj.obj (op V)) :
    ((t)^*[Ab.{u+1}].obj N.X).obj.obj (op (ProEt.mk (𝟙 T))) :=
  ((t)^*[Ab.{u+1}].obj N.X).obj.map (geometricProEtaleSection t V b).op
    (((upperStarLowerStarAdjunction Ab.{u+1} t).unit.app N.X).hom.app (op V) m)

private def forgetAt (ℓ : ℕ) [Fact ℓ.Prime] (t : T ⟶ B) :
    Mod.forget (coeff ℓ B) ⋙ (t)^*[Ab.{u+1}] ⋙ sheafToPresheaf (ProEt.topology T) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T))) ≅
    ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ) ⋙ forget₂ _ Ab.{u+1} := by
  let E := sheafToPresheaf (ProEt.topology T) Ab.{u+1} ⋙
    (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T)))
  let G := CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t
  exact (Functor.associator (Mod.forget (coeff ℓ B)) (upperStar Ab.{u+1} t) E).symm ≪≫
    Functor.isoWhiskerRight
      (CondensedRing.upperStarForgetIso (Profinite.padicAlgClRingObj ℓ) t) E ≪≫
    Functor.associator G (Mod.forget (coeff ℓ T)) E ≪≫
    Functor.isoWhiskerLeft G (fieldFiberForgetIso ℓ Ω) ≪≫
    (Functor.associator G (fieldFiber Ω ℓ) (forget₂ _ Ab.{u+1})).symm

private lemma germ_value (x : B) (N : Modules ℓ B) (V : B.ProEt)
    (b : (residueProEtalePoint B x).fiber.obj V) (m : N.X.obj.obj (op V)) :
    condensedQbarGerm ℓ B x N V b m = (geometricFiberForgetIso ℓ B x).hom.app N
      (liftValue (geometricPoint B x) N V b.down m) := rfl

unseal CondensedQbarGeometricEvaluation.fiber

private def asField (x : B) (ℓ : ℕ) [Fact ℓ.Prime] :
    CondensedQbarGeometricEvaluation.fiber ℓ B x ≅
      (geometricPoint B x)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
        fieldFiber (AlgebraicClosure (B.residueField x)) ℓ :=
  Iso.refl _

private lemma asField_forget (ℓ : ℕ) [Fact ℓ.Prime] (x : B) :
    geometricFiberForgetIso ℓ B x ≪≫ Functor.isoWhiskerRight (asField x ℓ) (forget₂ _ Ab.{u+1}) =
      forgetAt ℓ (geometricPoint B x) := by
  unfold asField
  rw [Functor.isoWhiskerRight_refl, Iso.trans_refl]
  rfl

private lemma eval_lift (t : T ⟶ B)
    {G : Modules ℓ B ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : G ≅ (t)^*⟦Λ⟧ ⋙ fieldFiber Ω ℓ)
    (J : Mod.forget (coeff ℓ B) ⋙ (t)^*[Ab.{u+1}] ⋙ sheafToPresheaf (ProEt.topology T) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T))) ≅ G ⋙ forget₂ _ Ab.{u+1})
    (hJ : J ≪≫ Functor.isoWhiskerRight e (forget₂ _ Ab.{u+1}) = forgetAt ℓ t)
    (N : Modules ℓ B) (V : B.ProEt) (b : Over.mk t ⟶ (ProEt.forget B).obj V)
    (m : N.X.obj.obj (op V)) :
    e.hom.app N (J.hom.app N (liftValue t N V b m)) = fieldGerm t N V b.left (Over.w b) m :=
  congrArg (fun i => i.hom.app N (liftValue t N V b m)) hJ

end Evaluation

section Transport
variable {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {t : Spec (CommRingCat.of K) ⟶ X} (g : Y ⟶ X) (c : Spec (CommRingCat.of L) ⟶ Y)
    (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [IsIso a] (ha : a ≫ t = c ≫ g)
    {G : Modules ℓ X ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    {H : Modules ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (i : G ≅ (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber K ℓ)
    (j : H ≅ (c)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber L ℓ)

private def compareAt : G ≅ (g)^*⟦Λ⟧ ⋙ H :=
  i ≪≫ fieldTransportIso a ha ℓ ≪≫ fieldBaseIso ℓ c g ≪≫ Functor.isoWhiskerLeft (g)^*⟦Λ⟧ j.symm

private lemma compareAt_apply (M : Modules ℓ X) (V : X.ProEt)
    (b : Spec (CommRingCat.of K) ⟶ V.left) (hb : b ≫ V.hom = t)
    (e : (a ≫ b) ≫ V.hom = c ≫ g) (m : M.X.obj.obj (op V))
    (v : G.obj M) (w : H.obj ((g)^*⟦Λ⟧.obj M))
    (hv : i.hom.app M v = fieldGerm t M V b hb m)
    (hw : j.hom.app _ w = fieldGerm c ((g)^*⟦Λ⟧.obj M) ((proEtaleBaseChange g).obj V)
      (pullback.lift (a ≫ b) c e) (show pullback.lift (a ≫ b) c e ≫ pullback.snd V.hom g = c
        from pullback.lift_snd _ _ _) (pullSection g M V m)) :
    (compareAt g c a ha i j).hom.app M v = w := by
  change j.inv.app _ ((fieldBaseIso ℓ c g).hom.app M (fieldTransport a ha M (i.hom.app M v))) = w
  rw [hv, fieldTransport_germ a ha M V _ _ e, fieldGerm_comp, ← hw]
  exact ConcreteCategory.congr_hom (j.hom_inv_id_app _) w

private lemma compareAt_lift
    (I : Mod.forget (coeff ℓ X) ⋙ (t)^*[Ab.{u+1}] ⋙
      sheafToPresheaf (ProEt.topology (Spec (.of K))) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 (Spec (.of K))))) ≅ G ⋙ forget₂ _ Ab.{u+1})
    (J : Mod.forget (coeff ℓ Y) ⋙ (c)^*[Ab.{u+1}] ⋙
      sheafToPresheaf (ProEt.topology (Spec (.of L))) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 (Spec (.of L))))) ≅ H ⋙ forget₂ _ Ab.{u+1})
    (hI : I ≪≫ Functor.isoWhiskerRight i (forget₂ _ Ab.{u+1}) = forgetAt ℓ t)
    (hJ : J ≪≫ Functor.isoWhiskerRight j (forget₂ _ Ab.{u+1}) = forgetAt ℓ c)
    (M : Modules ℓ X) (V : X.ProEt) (b : Over.mk t ⟶ (ProEt.forget X).obj V)
    (e : (a ≫ b.left) ≫ V.hom = c ≫ g)
    (v : Over.mk c ⟶ (ProEt.forget Y).obj ((proEtaleBaseChange g).obj V))
    (hv : v.left = pullback.lift (a ≫ b.left) c e) (m : M.X.obj.obj (op V)) :
    (compareAt g c a ha i j).hom.app M (I.hom.app M (liftValue t M V b m)) =
      J.hom.app ((g)^*⟦Λ⟧.obj M) (liftValue c ((g)^*⟦Λ⟧.obj M)
        ((proEtaleBaseChange g).obj V) v (pullSection g M V m)) := by
  refine compareAt_apply g c a ha i j M V b.left (Over.w b) e m _ _
    (eval_lift t i I hI M V b m) ?_
  rw [eval_lift c j J hJ]
  congr 1
end Transport

variable (g : Y ⟶ X) (a : Spec (CommRingCat.of (AlgebraicClosure (Y.residueField y))) ⟶
    Spec (CommRingCat.of (AlgebraicClosure (X.residueField x)))) [IsIso a]
    (ha : a ≫ geometricPoint X x = geometricPoint Y y ≫ g)

/-- The comparison associated to a specified isomorphism between the two
geometric points over the target. -/
def pointIso (ℓ : ℕ) [Fact ℓ.Prime] :
    fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y y :=
  compareAt g (geometricPoint Y y) a ha (asField x ℓ) (asField y ℓ)

/-- The same lift works for all modules and all their sections. -/
lemma pointIso_pullsGerms (ℓ : ℕ) [Fact ℓ.Prime] : PullsGerms g (pointIso g a ha ℓ) := by
  intro V b
  have e : (a ≫ b.down.left) ≫ V.hom = geometricPoint Y y ≫ g := by
    rw [Category.assoc, show b.down.left ≫ V.hom = geometricPoint X x from Over.w b.down, ha]
  let v : Over.mk (geometricPoint Y y) ⟶ (ProEt.forget Y).obj ((proEtaleBaseChange g).obj V) :=
    Over.homMk (pullback.lift (a ≫ b.down.left) (geometricPoint Y y) e)
      (pullback.lift_snd _ _ _)
  refine ⟨ULift.up v, ?_⟩
  intro M m
  rw [germ_value, germ_value]
  exact compareAt_lift g (geometricPoint Y y) a ha (asField x ℓ) (asField y ℓ)
    (geometricFiberForgetIso ℓ X x) (geometricFiberForgetIso ℓ Y y) (asField_forget ℓ x)
    (asField_forget ℓ y) M V b.down e v rfl m

end Langlands.Ngo.Nonstandard.capSections
