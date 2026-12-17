import Langlands.AlgebraicGeometry.CondensedQbarSpecializationUnit
import WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence

/-! # Transport of the unit at a geometric point -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonObj Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

namespace FiberUnit

variable {X Y : Scheme.{u}}

private def unitAt (R : Sheaf (ProEt.topology X) Ab.{u + 1}) [MonObj R] (U : X.ProEt) :
    R.obj.obj (op U) :=
  (η[(sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).obj R]).app (op U)
    (ULift.up (1 : ℤ))

private lemma unit_map {R S : Sheaf (ProEt.topology X) Ab.{u + 1}} [MonObj R] [MonObj S]
    (g : R ⟶ S) [IsMonHom g] (U : X.ProEt) :
    g.hom.app (op U) (unitAt R U) = unitAt S U := by
  let F := sheafToPresheaf (ProEt.topology X) Ab.{u + 1}
  have h := NatTrans.congr_app (IsMonHom.one_hom (F.map g)) (op U)
  exact ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))

private lemma unit_restrict (R : Sheaf (ProEt.topology X) Ab.{u + 1}) [MonObj R]
    {U V : X.ProEt} (g : U ⟶ V) :
    R.obj.map g.op (unitAt R V) = unitAt R U := by
  have h := (η[(sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).obj R]).naturality g.op
  exact ConcreteCategory.congr_hom h.symm (ULift.up (1 : ℤ))

private lemma push_unit (f : X ⟶ Y)
    (R : Sheaf (ProEt.topology X) Ab.{u + 1}) [MonObj R] (U : Y.ProEt) :
    unitAt ((lowerStar Ab.{u + 1} f).obj R) U =
      unitAt R ((proEtaleBaseChange f).obj U) := by
  let B : Y.ProEt ⥤ X.ProEt := proEtaleBaseChange f
  have hY : ((ProEt.topology Y).W (A := Ab.{u + 1})).IsMonoidal := GrothendieckTopology.W.monoidal
  have hX : ((ProEt.topology X).W (A := Ab.{u + 1})).IsMonoidal := GrothendieckTopology.W.monoidal
  have h := @Functor.ε_sheafToPresheaf_app_comp_ε_sheafPushforwardContinuous_app
    Y.ProEt _ X.ProEt _ B Ab.{u + 1} _ _ _ (ProEt.topology Y) (ProEt.topology X)
    hY _ _ hX _ (op U)
  have ht := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
  have ht' := congrArg (fun y : (𝟙_ (Sheaf (ProEt.topology X) Ab.{u + 1})).obj.obj
    (B.op.obj (op U)) => (η[R]).hom.app (B.op.obj (op U)) y) ht
  exact ht'

private lemma adjunction_unit (f : X ⟶ Y)
    (R : Sheaf (ProEt.topology Y) Ab.{u + 1}) [MonObj R] (U : Y.ProEt) :
    ((upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app R).hom.app (op U) (unitAt R U) =
      unitAt ((upperStar Ab.{u + 1} f).obj R) ((proEtaleBaseChange f).obj U) := by
  have : IsMonHom ((upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app R) :=
    (upperStarLowerStarAdjunction Ab.{u + 1} f).isMonHom_unitAlgHom R
  have h := unit_map ((upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app R) U
  exact h.trans (push_unit f ((upperStar Ab.{u + 1} f).obj R) U)

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma regular_pullback (f : X ⟶ Y) :
    (CondensedRing.upperStarForgetIso (Profinite.padicAlgClRingObj ℓ) f).hom.app
        (Mod.regular (coeff ℓ Y)) ≫ (condensedQbarRegularPullbackIso ℓ f).hom.hom =
      condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) f := by
  let R := coeff ℓ Y
  let M := ((upperStar Ab.{u + 1} f).mapMod R).obj (Mod.regular R)
  have h := CondensedRing.extendUnitHom_extendScalarsIsoComapInv_hom_app
    (Profinite.padicAlgClRingObj ℓ) f M
  let g := condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) f
  unfold condensedQbarRegularPullbackIso
  exact ((Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) h)).trans (Category.id_comp g)

private lemma field_map_unit {A : Ab.{u + 1}} [MonObj A]
    (g : A ⟶ AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl ℓ))) [IsMonHom g] :
    (g (η[A] (ULift.up (1 : ℤ)))).down = 1 := by
  have h := ConcreteCategory.congr_hom (IsMonHom.one_hom g) (ULift.up (1 : ℤ))
  exact congrArg ULift.down h

private lemma field_unit (K : Type u) [Field K] [IsAlgClosed K] :
    fieldRegularCoordinates K ℓ
      (unitAt (coeff ℓ (Spec (.of K))) (ProEt.mk (𝟙 _))) = 1 := by
  exact field_map_unit ℓ (fieldCoefficientIso K ℓ).hom.hom

attribute [local semireducible] fiber fiberRegularCoordinates

private lemma explicit_coordinates (x : X)
    (v : (fiber ℓ X x).obj (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))) :
    fiberRegularCoordinates ℓ X x v =
      fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ
        ((fieldFiber (AlgebraicClosure (X.residueField x)) ℓ).map
          (condensedQbarRegularPullbackIso ℓ (geometricPoint X x)).hom v) :=
  rfl

private lemma explicit_forget (x : X) (M : Modules ℓ X)
    (z : ((upperStar Ab.{u + 1} (geometricPoint X x)).obj M.X).obj.obj
      (op (ProEt.mk (𝟙 _)))) :
    (geometricFiberForgetIso ℓ X x).hom.app M z =
      ((CondensedRing.upperStarForgetIso (Profinite.padicAlgClRingObj ℓ)
        (geometricPoint X x)).hom.app M).hom.app (op (ProEt.mk (𝟙 _))) z :=
  rfl

private lemma explicit_map (K : Type u) [Field K] [IsAlgClosed K]
    {M N : Modules ℓ (Spec (.of K))} (g : M ⟶ N) (z : (fieldFiber K ℓ).obj M) :
    (fieldFiber K ℓ).map g z = g.hom.hom.app (op (ProEt.mk (𝟙 _))) z :=
  rfl

private lemma forget_map (x : X) (M : Modules ℓ X)
    (N : Modules ℓ (Spec (.of (AlgebraicClosure (X.residueField x)))))
    (g : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
      (geometricPoint X x)).obj M ⟶ N)
    (z : ((upperStar Ab.{u + 1} (geometricPoint X x)).obj M.X).obj.obj
      (op (ProEt.mk (𝟙 _)))) :
    (fieldFiber (AlgebraicClosure (X.residueField x)) ℓ).map g
        ((geometricFiberForgetIso ℓ X x).hom.app M z) =
      (((CondensedRing.upperStarForgetIso (Profinite.padicAlgClRingObj ℓ)
        (geometricPoint X x)).hom.app M ≫ g.hom).hom.app (op (ProEt.mk (𝟙 _))) z) := by
  refine (explicit_map ℓ _ g _).trans ?_
  exact congrArg (fun v => g.hom.hom.app (op (ProEt.mk (𝟙 _))) v) (explicit_forget ℓ x M z)

private lemma coordinates (x : X)
    (z : ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X)).obj.obj
      (op (ProEt.mk (𝟙 _)))) :
    fiberRegularCoordinates ℓ X x
        ((geometricFiberForgetIso ℓ X x).hom.app (Mod.regular (coeff ℓ X)) z) =
      fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ
        ((condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) (geometricPoint X x)).hom.app
          (op (ProEt.mk (𝟙 _))) z) := by
  have h₁ := explicit_coordinates ℓ x ((geometricFiberForgetIso ℓ X x).hom.app (Mod.regular (coeff ℓ X)) z)
  refine h₁.trans ?_
  apply congrArg (fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ)
  refine (forget_map ℓ x (Mod.regular (coeff ℓ X)) _
    (condensedQbarRegularPullbackIso ℓ (geometricPoint X x)).hom z).trans ?_
  exact congrArg (fun h => h.hom.app (op (ProEt.mk (𝟙 _))) z)
    (regular_pullback ℓ (geometricPoint X x))

private lemma explicit_germ (x : X) (M : Modules ℓ X) (U : X.ProEt)
    (a : (residueProEtalePoint X x).fiber.obj U) (m : M.X.obj.obj (op U)) :
    let f := geometricPoint X x
    condensedQbarGerm ℓ X x M U a m =
      (geometricFiberForgetIso ℓ X x).hom.app M
        (((upperStar Ab.{u + 1} f).obj M.X).obj.map (geometricProEtaleSection f U a.down).op
          (((upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app M.X).hom.app (op U) m)) :=
  rfl

private lemma pull_unit (f : Y ⟶ X) (R : Sheaf (ProEt.topology X) Ab.{u + 1}) [MonObj R]
    (U : X.ProEt) (T : Y.ProEt) (g : T ⟶ (proEtaleBaseChange f).obj U) :
    ((upperStar Ab.{u + 1} f).obj R).obj.map g.op
      (((upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app R).hom.app (op U) (unitAt R U)) =
      unitAt ((upperStar Ab.{u + 1} f).obj R) T :=
  (congrArg (fun v => ((upperStar Ab.{u + 1} f).obj R).obj.map g.op v)
    (adjunction_unit f R U)).trans (unit_restrict _ g)

private lemma pull_map (f : Y ⟶ X) :
    (condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) f).hom.app (op (ProEt.mk (𝟙 _)))
      (unitAt ((upperStar Ab.{u + 1} f).obj (coeff ℓ X)) (ProEt.mk (𝟙 _))) =
        unitAt (coeff ℓ Y) (ProEt.mk (𝟙 _)) :=
  unit_map (R := (upperStar Ab.{u + 1} f).obj (coeff ℓ X)) (S := coeff ℓ Y)
    (condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) f) (ProEt.mk (𝟙 _))

attribute [local irreducible] fiber fiberRegularCoordinates

private lemma coordinates_of (x : X)
    (z : ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X)).obj.obj
      (op (ProEt.mk (𝟙 _))))
    (h : fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ
        ((condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) (geometricPoint X x)).hom.app
          (op (ProEt.mk (𝟙 _))) z) = 1) :
    fiberRegularCoordinates ℓ X x
      ((geometricFiberForgetIso ℓ X x).hom.app (Mod.regular (coeff ℓ X)) z) = 1 :=
  (coordinates ℓ x z).trans h

private lemma geometric_pull_map (x : X) :
    (condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) (geometricPoint X x)).hom.app
      (op (ProEt.mk (𝟙 _))) (unitAt ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X))
        (ProEt.mk (𝟙 _))) =
      unitAt (coeff ℓ (Spec (.of (AlgebraicClosure (X.residueField x))))) (ProEt.mk (𝟙 _)) :=
  pull_map ℓ (geometricPoint X x)

private lemma geometric_field_unit (x : X) :
    fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ
      (unitAt (coeff ℓ (Spec (.of (AlgebraicClosure (X.residueField x))))) (ProEt.mk (𝟙 _))) = 1 :=
  field_unit ℓ (AlgebraicClosure (X.residueField x))

private lemma geometric_pull_coordinate (x : X) :
    fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ
      ((condensedPullbackHom (Profinite.padicAlgClRingObj ℓ) (geometricPoint X x)).hom.app
        (op (ProEt.mk (𝟙 _))) (unitAt ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X))
          (ProEt.mk (𝟙 _)))) = 1 :=
  (congrArg (fieldRegularCoordinates (AlgebraicClosure (X.residueField x)) ℓ)
    (geometric_pull_map ℓ x)).trans (geometric_field_unit ℓ x)

private lemma coord_one (x : X) :
    fiberRegularCoordinates ℓ X x
      ((geometricFiberForgetIso ℓ X x).hom.app (Mod.regular (coeff ℓ X))
        (unitAt ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X))
          (ProEt.mk (𝟙 _)))) = 1 :=
  coordinates_of ℓ x (unitAt ((upperStar Ab.{u + 1} (geometricPoint X x)).obj
    (coeff ℓ X)) (ProEt.mk (𝟙 _)))
    (geometric_pull_coordinate ℓ x)

private lemma germ_unit_eq (x : X) (U : X.ProEt)
    (a : (residueProEtalePoint X x).fiber.obj U) :
    condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a (condensedQbarOne ℓ X U) =
      (geometricFiberForgetIso ℓ X x).hom.app (Mod.regular (coeff ℓ X))
        (unitAt ((upperStar Ab.{u + 1} (geometricPoint X x)).obj (coeff ℓ X))
          (ProEt.mk (𝟙 _))) := by
  have h₁ := explicit_germ ℓ x (Mod.regular (coeff ℓ X)) U a (condensedQbarOne ℓ X U)
  have h₂ := pull_unit (geometricPoint X x) (coeff ℓ X) U _
    (geometricProEtaleSection (geometricPoint X x) U a.down)
  have h₃ := congrArg (fun v => (geometricFiberForgetIso ℓ X x).hom.app
    (Mod.regular (coeff ℓ X)) v) h₂
  exact h₁.trans h₃

private lemma germ (X : Scheme.{u}) (x : X) (U : X.ProEt)
    (a : (residueProEtalePoint X x).fiber.obj U) :
    fiberRegularCoordinates ℓ X x
      (condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a (condensedQbarOne ℓ X U)) = 1 := by
  exact (congrArg (fiberRegularCoordinates ℓ X x) (germ_unit_eq ℓ x U a)).trans (coord_one ℓ x)

private lemma linear_identity {k : Type*} [Field k] {V W : ModuleCat.{u + 1} k}
    (c : V ≃ₗ[k] k) (d : W ≃ₗ[k] k) (L : V ⟶ W) (v : V)
    (hv : c v = 1) (hw : d (L v) = 1) (z : V) : d (L z) = c z := by
  have h : c z • v = z := c.injective (by rw [map_smul, hv, smul_eq_mul, _root_.mul_one])
  calc
    d (L z) = d (L (c z • v)) := by rw [h]
    _ = c z := by rw [map_smul, map_smul, hw, smul_eq_mul, _root_.mul_one]

private lemma transport_apply {s t : X} {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    {α : fiber ℓ X t ⟶ fiber ℓ X s} (hα : TransportsGeometricGerms ℓ X s t f α)
    (M : Modules ℓ X) (U : X.ProEt) (a : (residueProEtalePoint X t).fiber.obj U)
    (m : M.X.obj.obj (op U)) :
    α.app M (condensedQbarGerm ℓ X t M U a m) =
      condensedQbarGerm ℓ X s M U (f.hom.app U a) m :=
  ConcreteCategory.congr_hom (hα M U a) m

private lemma exists_lift (X : Scheme.{u}) (t : X) :
    ∃ U : X.ProEt, Nonempty ((residueProEtalePoint X t).fiber.obj U) :=
  ⟨ProEt.mk (𝟙 X), ⟨⟨Over.homMk (geometricPoint X t) (Category.comp_id _)⟩⟩⟩

private lemma transport (M : Modules ℓ X)
    (c : ∀ x : X, (fiber ℓ X x).obj M ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ)
    (e : ∀ U : X.ProEt, M.X.obj.obj (op U))
    (hc : ∀ (x : X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
      c x (condensedQbarGerm ℓ X x M U a (e U)) = 1)
    (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
    (α : fiber ℓ X t ⟶ fiber ℓ X s) (hα : TransportsGeometricGerms ℓ X s t f α)
    (z : (fiber ℓ X t).obj M) : c s (α.app M z) = c t z := by
  obtain ⟨U, ⟨a⟩⟩ := exists_lift X t
  have he := transport_apply ℓ hα M U a (e U)
  have h₂ := (congrArg (c s) he).trans (hc s U (f.hom.app U a))
  exact linear_identity (c t) (c s) (α.app M) _ (hc t U a) h₂ z

private lemma transport_one_of (X : Scheme.{u})
    (hc : ∀ (x : X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
      fiberRegularCoordinates ℓ X x
        (condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a (condensedQbarOne ℓ X U)) = 1) :
    ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      ∀ z : (fiber ℓ X t).obj (Mod.regular (coeff ℓ X)),
        fiberRegularCoordinates ℓ X s (α.app (Mod.regular (coeff ℓ X)) z) =
          fiberRegularCoordinates ℓ X t z :=
  transport ℓ (Mod.regular (coeff ℓ X)) (fiberRegularCoordinates ℓ X) (condensedQbarOne ℓ X) hc

private lemma transport_one (X : Scheme.{u}) :
    ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      ∀ z : (fiber ℓ X t).obj (Mod.regular (coeff ℓ X)),
        fiberRegularCoordinates ℓ X s (α.app (Mod.regular (coeff ℓ X)) z) =
          fiberRegularCoordinates ℓ X t z :=
  transport_one_of ℓ X (germ ℓ X)

end FiberUnit

/-- The coefficient unit gives a normalized generator at every geometric point. -/
theorem condensedQbarSpecializationUnit : CondensedQbarSpecializationUnitStatement.{u} := by
  intro ℓ _ X
  -- Compare representatives before evaluating the coordinate equivalences.
  constructor
  · intro x U a
    refine Eq.trans ?_ (FiberUnit.germ ℓ X x U a)
    apply congrArg
    as_aux_lemma => rfl
  · intro s t f α hα z
    refine Eq.trans ?_ ((FiberUnit.transport_one ℓ X s t f α hα z).trans ?_)
    · apply congrArg
      as_aux_lemma => rfl
    · apply congrArg
      as_aux_lemma => rfl

end Langlands.AlgebraicGeometry
