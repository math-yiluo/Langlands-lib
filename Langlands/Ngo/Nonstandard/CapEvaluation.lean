import Langlands.Ngo.Nonstandard.CapGenerator
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidal

/-! # Computing the action of a lifted class on germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {T M N : Modules ℓ X}

namespace capSections
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.MonObj

/-- The section of a module map out of the regular module on all neighbourhoods. -/
def regularSection (b : 𝟙_ (Modules ℓ X) ⟶ T) : 𝟙_ (X.ProEtᵒᵖ ⥤ Ab.{u+1}) ⟶ T.X.obj :=
  ε (sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u+1}) ≫ (Mod.regularHomAddEquiv T b).hom

private def unitSection (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) :
    𝟙_ (X.ProEtᵒᵖ ⥤ Ab.{u+1}) ⟶ (coeff ℓ X).obj :=
  ε (sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u+1}) ≫ (η[coeff ℓ X]).hom

private theorem unit (M : Modules ℓ X) :
    unitSection ℓ X ▷ M.X.obj ≫ capSections (λ_ M).hom = (λ_ M.X.obj).hom := by
  let F := sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u+1}
  change (ε F ≫ F.map (η[coeff ℓ X])) ▷ F.obj M.X ≫ Functor.LaxMonoidal.μ F (coeff ℓ X) M.X ≫
    F.map (Mod.tensorObjπ (Mod.regular (coeff ℓ X)) M ≫ (λ_ M).hom.hom) = (λ_ (F.obj M.X)).hom
  rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp,
    Mod.tensorObjπ_regular_leftUnitor_hom, ModObj.one_smul_self, left_unitality]

theorem regularSection_action (b : 𝟙_ (Modules ℓ X) ⟶ T) (f : T ⊗ M ⟶ N) :
    regularSection b ▷ M.X.obj ≫ capSections f = (λ_ M.X.obj).hom ≫
      ((λ_ M).inv ≫ b ▷ M ≫ f).hom.hom := by
  let g := (λ_ M).inv ≫ b ▷ M ≫ f
  have e : b.hom.hom ▷ M.X.obj ≫ capSections f = capSections (λ_ M).hom ≫ g.hom.hom := by
    rw [← tensorHom_id]
    exact naturality (f := (λ_ M).hom) (f' := f) b (𝟙 M) g (by
      unfold g
      rw [tensorHom_id, Iso.hom_inv_id_assoc])
  have eb : regularSection b = unitSection ℓ X ≫ b.hom.hom := by
    rw [unitSection, Category.assoc]
    rfl
  rw [eb, comp_whiskerRight_assoc, e, ← Category.assoc, unit]

theorem regularSection_apply (b : 𝟙_ (Modules ℓ X) ⟶ T) (f : T ⊗ M ⟶ N) (U : X.ProEt)
    (q : M.X.obj.obj (op U)) :
    (capSections f).app (op U) ((regularSection b).app (op U) (ULift.up 1) ⊗ₜ[ℤ] q) =
      ((λ_ M).inv ≫ b ▷ M ≫ f).hom.hom.app (op U) q := by
  have h := congrArg (fun t => (t.app (op U)).hom (ULift.up (1 : ℤ) ⊗ₜ[ℤ] q))
    (regularSection_action b f)
  change (capSections f).app (op U) ((regularSection b).app (op U) (ULift.up 1) ⊗ₜ[ℤ] q) =
    ((λ_ M).inv ≫ b ▷ M ≫ f).hom.hom.app (op U)
    ((λ_ (M.X.obj.obj (op U))).hom.hom (ULift.up 1 ⊗ₜ[ℤ] q)) at h
  rw [AddCommGrpCat.MonoidalCategory.leftUnitor_hom_tmul, one_smul ℤ] at h
  exact h

private theorem germ_formula (x : X) :
    ∃ e : Mod.forget (coeff ℓ X) ⋙ (residueProEtalePoint X x).sheafFiber (A := Ab.{u+1}) ≅
        fiber ℓ X x ⋙ forget₂ _ Ab.{u+1},
      ∀ (M : Modules ℓ X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
        (residueProEtalePoint X x).toPresheafFiber U a M.X.obj ≫ e.hom.app M =
          condensedQbarGerm ℓ X x M U a := by
  obtain ⟨e, he⟩ := proEtaleGeometricEvaluation Ab.{u+1} X
    (AlgebraicClosure (X.residueField x)) (geometricPoint X x)
  refine ⟨Functor.isoWhiskerLeft (Mod.forget (coeff ℓ X)) e ≪≫ geometricFiberForgetIso ℓ X x, ?_⟩
  intro M U a
  exact (congrArg (· ≫ (geometricFiberForgetIso ℓ X x).hom.app M) (he M.X U a.down)).trans
    (Category.assoc _ _ _)

theorem regularSection_germ (b : 𝟙_ (Modules ℓ X) ⟶ T) (x : X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) :
    condensedQbarGerm ℓ X x T U a ((regularSection b).app (op U) (ULift.up 1)) =
      condensedQbarGerm ℓ X x T (Scheme.ProEt.mk (𝟙 X)) (terminalLift X x)
        (Sheaf.unitHomEval (Scheme.ProEt.mk (𝟙 X)) (Mod.regularHomAddEquiv T b)) := by
  let t := Scheme.ProEt.isTerminalMkId X
  let p := residueProEtalePoint X x
  have ha : p.fiber.map (t.from U) a = terminalLift X x := by
    apply ULift.ext
    exact Over.mkIdTerminal.hom_ext (p.fiber.map (t.from U) a).down (terminalLift X x).down
  have h : T.X.obj.map (t.from U).op ≫ condensedQbarGerm ℓ X x T U a =
      condensedQbarGerm ℓ X x T (Scheme.ProEt.mk (𝟙 X)) (terminalLift X x) := by
    obtain ⟨e, he⟩ := germ_formula (ℓ := ℓ) x
    rw [← he, ← he, ← Category.assoc, ← ha, p.toPresheafFiber_w]
  rw [regularSection, Sheaf.ε_comp_hom_app_eq t]
  exact ConcreteCategory.congr_hom h _

theorem map_germ (x : X) (g : M ⟶ N) (U : X.ProEt)
    (a : (residueProEtalePoint X x).fiber.obj U) (q : M.X.obj.obj (op U)) :
    (fiber ℓ X x).map g (condensedQbarGerm ℓ X x M U a q) =
      condensedQbarGerm ℓ X x N U a (g.hom.hom.app (op U) q) := by
  obtain ⟨e, he⟩ := germ_formula (ℓ := ℓ) x
  suffices h : condensedQbarGerm ℓ X x M U a ≫ (forget₂ _ Ab.{u+1}).map ((fiber ℓ X x).map g) =
      g.hom.hom.app (op U) ≫ condensedQbarGerm ℓ X x N U a from ConcreteCategory.congr_hom h q
  erw [← he, ← he, Category.assoc]
  refine (congrArg ((residueProEtalePoint X x).toPresheafFiber U a M.X.obj ≫ ·)
    (e.hom.naturality g).symm).trans ?_
  erw [← Category.assoc, ← Category.assoc (g.hom.hom.app _)]
  exact congrArg (· ≫ e.hom.app N)
    ((residueProEtalePoint X x).toPresheafFiber_naturality g.hom.hom U a)

end capSections

namespace derivedCap

attribute [local instance 100001] localCapMonoidal

variable [TopologicalSpace.NoetherianSpace X] {H A : Db ℓ X} (c : H ⊗ A ⟶ A)
    (a : (𝟙_ (Db ℓ X))⟦(1 : ℤ)⟧ ⟶ H) (x : X)

/-- The action of the germ of a lifted class on each homogeneous summand. -/
theorem capClassValue_of (m : ℤ) (z : stalkSpace ℓ A x m) :
    derivedCap c x (capClassValue ℓ X x H a) (DirectSum.of (stalkSpace ℓ A x) m z) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1)
        (((stalk ℓ X x m).map (capGenerator ℓ c a) ≫ (capStalkShift ℓ x m).hom.app A) z) := by
  obtain ⟨U, t, q, rfl⟩ := (condensedQbarSpecialization ℓ X).1 x ((ordinary ℓ X m).obj A) z
  have h : condensedQbarGerm ℓ X x ((ordinary ℓ X (-1)).obj H) U t
      ((capSections.regularSection (classMap a)).app (op U) (ULift.up 1)) =
      capClassValue ℓ X x H a := capSections.regularSection_germ (classMap a) x U t
  rw [← h, computes c x m U t, capSections.regularSection_apply, ← classMap_stalk]
  exact congrArg (DirectSum.of (stalkSpace ℓ A x) (m - 1))
    (capSections.map_germ x _ U t q).symm

end derivedCap
end Langlands.Ngo.Nonstandard
