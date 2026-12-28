import Langlands.Ngo.Nonstandard.ColumnPoint

/-! # Base change of geometric lifts and specialization on the ambient scheme -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard.capSections
open Geometry.Perverse Langlands.AlgebraicGeometry

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

section Lifts
variable (g : Y ⟶ X) (a : Spec (.of (AlgebraicClosure (Y.residueField y))) ⟶
    Spec (.of (AlgebraicClosure (X.residueField x)))) [IsIso a]
    (ha : a ≫ geometricPoint X x = geometricPoint Y y ≫ g)

/-- Base change of the lifts of a geometric point on each weakly étale neighbourhood. -/
def liftEquiv (V : X.ProEt) : (residueProEtalePoint X x).fiber.obj V ≃
    (residueProEtalePoint Y y).fiber.obj ((proEtaleBaseChange g).obj V) where
  toFun b := ULift.up (Over.homMk (pullback.lift (a ≫ b.down.left) (geometricPoint Y y)
    (show (a ≫ b.down.left) ≫ V.hom = geometricPoint Y y ≫ g by
      rw [Category.assoc, show b.down.left ≫ V.hom = geometricPoint X x from Over.w b.down, ha]))
    (pullback.lift_snd _ _ _))
  invFun b := ULift.up (Over.homMk (inv a ≫ b.down.left ≫ pullback.fst V.hom g) (by
    change (inv a ≫ b.down.left ≫ pullback.fst V.hom g) ≫ V.hom = geometricPoint X x
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc b.down.left,
      show b.down.left ≫ pullback.snd V.hom g = geometricPoint Y y from Over.w b.down, ← ha,
      IsIso.inv_hom_id_assoc]))
  left_inv b := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    change inv a ≫ pullback.lift (a ≫ b.down.left) (geometricPoint Y y) _ ≫
      pullback.fst V.hom g = b.down.left
    rw [pullback.lift_fst, IsIso.inv_hom_id_assoc]
  right_inv b := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    change pullback.lift (a ≫ inv a ≫ b.down.left ≫ pullback.fst V.hom g)
      (geometricPoint Y y) _ = b.down.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsIso.hom_inv_id_assoc]
    · rw [pullback.lift_snd]
      exact (Over.w b.down).symm

/-- Naturality of the identification of lifts. -/
def liftComparison : (residueProEtalePoint X x).fiber ≅
    proEtaleBaseChange g ⋙ (residueProEtalePoint Y y).fiber :=
  NatIso.ofComponents (fun V => (liftEquiv g a ha V).toIso) (by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro b
    apply ULift.ext
    apply Over.OverMorphism.ext
    change pullback.lift (a ≫ b.down.left ≫ f.left) (geometricPoint Y y) _ =
      pullback.lift (a ≫ b.down.left) (geometricPoint Y y) _ ≫ ((proEtaleBaseChange g).map f).left
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc]
      erw [pullback.lift_snd]
      simp)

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

private lemma compareAt_apply (M : Modules ℓ X) (V : X.ProEt)
    (b : Spec (CommRingCat.of K) ⟶ V.left) (hb : b ≫ V.hom = t)
    (e : (a ≫ b) ≫ V.hom = c ≫ g) (m : M.X.obj.obj (op V))
    (v : G.obj M) (w : H.obj ((g)^*⟦Λ⟧.obj M))
    (hv : i.hom.app M v = fieldGerm t M V b hb m)
    (hw : j.hom.app _ w = fieldGerm c ((g)^*⟦Λ⟧.obj M) ((proEtaleBaseChange g).obj V)
      (pullback.lift (a ≫ b) c e) (show pullback.lift (a ≫ b) c e ≫ pullback.snd V.hom g = c
        from pullback.lift_snd _ _ _) (pullSection g M V m)) :
    (i ≪≫ fieldTransportIso a ha ℓ ≪≫ fieldBaseIso ℓ c g ≪≫ Functor.isoWhiskerLeft (g)^*⟦Λ⟧ j.symm).hom.app M v = w := by
  change j.inv.app _ ((fieldBaseIso ℓ c g).hom.app M (fieldTransport a ha M (i.hom.app M v))) = w
  rw [hv, fieldTransport_germ a ha M V _ _ e, fieldGerm_comp, ← hw]
  exact ConcreteCategory.congr_hom (j.hom_inv_id_app _) w

end Transport
lemma pointIso_lift (M : Modules ℓ X) (V : X.ProEt)
    (b : (residueProEtalePoint X x).fiber.obj V) (m : M.X.obj.obj (op V)) :
    (pointIso g a ha ℓ).hom.app M (condensedQbarGerm ℓ X x M V b m) =
      condensedQbarGerm ℓ Y y ((g)^*⟦Λ⟧.obj M) ((proEtaleBaseChange g).obj V)
        ((liftComparison g a ha).hom.app V b) (pullSection g M V m) := by
  have e : (a ≫ b.down.left) ≫ V.hom = geometricPoint Y y ≫ g := by
    rw [Category.assoc, show b.down.left ≫ V.hom = geometricPoint X x from Over.w b.down, ha]
  rw [germ_value, germ_value]
  refine compareAt_apply g (geometricPoint Y y) a ha (asField x ℓ) (asField y ℓ) M V
    b.down.left (Over.w b.down) e m _ _ (eval_lift _ _ _ (asField_forget ℓ x) M V b.down m) ?_
  exact eval_lift _ _ _ (asField_forget ℓ y) _ _ _ _

end Lifts
end Langlands.Ngo.Nonstandard.capSections

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Langlands.AlgebraicGeometry

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x y : X} {o t : Y} {g : Y ⟶ X}
    {θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y o}
    {θ' : fiber ℓ X y ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y t}

/-- The comparison of module fibres is induced by one natural identification of the lifts. -/
def ComparesLifts (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y o) : Prop :=
  ∃ e : (residueProEtalePoint X x).fiber ≅ proEtaleBaseChange g ⋙ (residueProEtalePoint Y o).fiber,
    ∀ (M : Modules ℓ X) (V : X.ProEt) (b : (residueProEtalePoint X x).fiber.obj V)
      (m : M.X.obj.obj (op V)), θ.hom.app M (condensedQbarGerm ℓ X x M V b m) =
        condensedQbarGerm ℓ Y o ((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)
          ((proEtaleBaseChange g).obj V) (e.hom.app V b) (capSections.pullSection g M V m)

lemma ComparesLifts.pulls (h : ComparesLifts g θ) : capSections.PullsGerms g θ := by
  obtain ⟨e, he⟩ := h
  exact fun V b => ⟨e.hom.app V b, fun M m => he M V b m⟩

/-- Apply the local specialization to a pulled module and return to the ambient fibre. -/
def ambientTransport (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y o)
    (θ' : fiber ℓ X y ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y t)
    (α : fiber ℓ Y o ⟶ fiber ℓ Y t) : fiber ℓ X x ⟶ fiber ℓ X y :=
  θ.hom ≫ Functor.whiskerLeft _ α ≫ θ'.inv

/-- Conjugation transports the map of site points as well as the map of module fibres. -/
theorem ComparesLifts.transport (h : ComparesLifts g θ) (h' : ComparesLifts g θ')
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o} {α : fiber ℓ Y o ⟶ fiber ℓ Y t}
    (hα : TransportsGeometricGerms ℓ Y t o f α) :
    ∃ e : residueProEtalePoint X y ⟶ residueProEtalePoint X x,
      TransportsGeometricGerms ℓ X y x e (ambientTransport g θ θ' α) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨⟨e.hom ≫ Functor.whiskerLeft (proEtaleBaseChange g) f.hom ≫ e'.inv⟩, ?_⟩
  intro M V b
  apply ConcreteCategory.hom_ext
  intro m
  let N := (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M
  let U := (proEtaleBaseChange g).obj V
  let c := f.hom.app U (e.hom.app V b)
  change θ'.inv.app M (α.app N (θ.hom.app M (condensedQbarGerm ℓ X x M V b m))) =
    condensedQbarGerm ℓ X y M V (e'.inv.app V c) m
  rw [he]
  have eq : α.app N (condensedQbarGerm ℓ Y o N U (e.hom.app V b) (capSections.pullSection g M V m)) =
      condensedQbarGerm ℓ Y t N U c (capSections.pullSection g M V m) :=
    ConcreteCategory.congr_hom (hα N U (e.hom.app V b)) (capSections.pullSection g M V m)
  rw [eq]
  have h₁ := he' M V (e'.inv.app V c) m
  rw [show e'.hom.app V (e'.inv.app V c) = c from ConcreteCategory.congr_hom (e'.inv_hom_id_app V) c] at h₁
  rw [← h₁]
  exact ConcreteCategory.congr_hom (θ'.hom_inv_id_app M) _

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

/-- An algebraic residue extension gives a simultaneous comparison on lifts,
module fibres and residue actions. -/
theorem exists_liftComparison (g : Y ⟶ X) {y : Y} (ℓ : ℕ) [Fact ℓ.Prime] (hx : g y = x)
    (hy : (g.residueFieldMap y).hom.IsIntegral) :
    ∃ (θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y y)
      (φ : ResidueGalois Y y →* ResidueGalois X x),
      ComparesLifts g θ ∧ RespectsResidue g θ φ := by
  subst x
  let K := X.residueField (g y)
  let L := Y.residueField y
  let f : K →+* L := (g.residueFieldMap y).hom
  let : Algebra K L := f.toAlgebra
  have : Algebra.IsIntegral K L := ⟨hy⟩
  let E := (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm
  let e := E.toRingEquiv
  have he (r : K) : e (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (f r) :=
    (E.commutes r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r)
  let a := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have ha : a.hom ≫ geometricPoint X (g y) = geometricPoint Y y ≫ g := by
    change Spec.map e.toCommRingCatIso.hom ≫ geometricPoint X (g y) = _
    unfold geometricPoint
    rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField y,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext r
    exact he r
  exact ⟨_, restrictClosureAut f e he, ⟨_, capSections.pointIso_lift g a.hom ha⟩,
    capSections.pointIso_respects g a.hom ha _ (restrictClosureAut_square f e he)⟩

end Langlands.Ngo.Nonstandard
