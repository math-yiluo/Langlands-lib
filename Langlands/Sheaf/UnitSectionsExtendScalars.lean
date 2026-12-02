import Langlands.MathlibBase
import WeilConjectures.CategoryTheory.Preadditive.CoyonedaSectionsExtendScalars
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsRegularEnd
import WeilConjectures.CategoryTheory.ModuleObjects.Monoidal
import WeilConjectures.SixFunctors.ProEtale.Adic.PadicIntModuleUpperStar

/-!
# Sections over the unit commute with extension of scalars

Let `C` be a braided monoidal abelian category whose tensor product preserves, in each variable,
the colimits indexed by categories in `Type`, and `χ : R ⟶ S` a morphism of commutative monoids
in `C`. The comparison of
weil-conjectures (`CategoryTheory.coyonedaSectionsExtendScalarsComparison`)
`B ⊗_A Hom(R, M) ⟶ Hom(S, S ⊗_R M)` relates the sections of an `R`-module `M` and of its
extension of scalars `S ⊗_R M` (`Mod.extendScalars χ`), where a commutative ring `A` acts on the
regular `R`-module and a commutative ring `B` on the regular `S`-module, compatibly with a ring
map `f : A →+* B` under the identification `S ⊗_R R ≅ S` (`regularIso χ`).

`isIso_comparison_app` proves that it is an isomorphism for every `M` when
- the unit `𝟙` is projective;
- the sections over the unit are strictly monoidal: `Hom(𝟙, X) ⊗ Hom(𝟙, Y) ⟶ Hom(𝟙, X ⊗ Y)`,
  `g ⊗ h ↦ λ⁻¹ ≫ (g ⊗ h)`, is bijective for all `X`, `Y`;
- every endomorphism of the regular `R`-module is the action of some `a ∈ A`, and `B` maps
  bijectively onto the endomorphisms of the regular `S`-module.

Then `S ⊗_R M` is the coequalizer of the two actions of `R` on `S ⊗ M`, and `Hom(𝟙, -)`
preserves it and turns it into `Hom(𝟙, S) ⊗ Hom(𝟙, M)` modulo the two actions of `Hom(𝟙, R)`,
which is `B ⊗_A Hom(R, M)`.

The module also proves:
- `isIso_comparison_app_of_iso`: the comparison for an additive functor `H` is an isomorphism at
  `M` if the comparison for a naturally isomorphic functor `H'` is, whatever the identifications
  of the units;
- `bijective_tensorSectionsMap`: the sections over the unit are strictly monoidal as soon as an
  additive strong monoidal functor `F : C ⥤ Ab` identifies `Hom(𝟙, X)` with `F(X)` through
  `g ↦ F(g)(1)`.
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory MonObj

open scoped ChangeOfRings TensorProduct

namespace Langlands.Sheaf.UnitSectionsExtendScalars

/-! ### Changing the functor -/

section Transfer

variable {C₁ C₂ : Type*} [Category.{w} C₁] [Category.{w} C₂] [Preadditive C₁] [Preadditive C₂]
  {A B : Type w} [CommRing A] [CommRing B] (f : A →+* B)
  {X₁ : C₁} {X₂ : C₂} (c₁ : A →+* (End X₁)ᵐᵒᵖ) (c₂ : B →+* (End X₂)ᵐᵒᵖ)

/-- If `B` acts on `X₂` through all its endomorphisms, these commute with each other. -/
lemma commute_of_surjective {c₂ : B →+* (End X₂)ᵐᵒᵖ}
    (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (x y : End X₂) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := hc₂ x
  obtain ⟨b, rfl⟩ := hc₂ y
  change (c₂ a).unop * (c₂ b).unop = (c₂ b).unop * (c₂ a).unop
  rw [← MulOpposite.unop_mul, ← MulOpposite.unop_mul, ← map_mul, ← map_mul, mul_comm]

variable {H H' : C₁ ⥤ C₂} [H.Additive] [H'.Additive] (θ : H ≅ H') (e : H.obj X₁ ≅ X₂)
  (e' : H'.obj X₁ ≅ X₂)

/-- The automorphism `e'⁻¹ ≫ θ⁻¹ ≫ e` of `X₂`. -/
def transferUnit : X₂ ≅ X₂ :=
  e'.symm ≪≫ θ.symm.app X₁ ≪≫ e

omit [Preadditive C₁] [H.Additive] [H'.Additive] in
variable {c₂} in
lemma transferUnit_comp_comm (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (b : B) :
    (transferUnit θ e e').hom ≫ (c₂ b).unop.asHom =
      (c₂ b).unop.asHom ≫ (transferUnit θ e e').hom := by
  have h := congrArg End.asHom
    (commute_of_surjective hc₂ (End.of (transferUnit θ e e').hom) (c₂ b).unop)
  rw [End.mul_asHom, End.mul_asHom] at h
  exact h.symm

omit [Preadditive C₁] [H.Additive] [H'.Additive] in
variable {c₂} in
lemma transferMap_smul_aux (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁) (b : B)
    (x : X₂ ⟶ H.obj M) :
    (transferUnit θ e e').hom ≫ ((c₂ b).unop.asHom ≫ x) ≫ θ.hom.app M =
      (c₂ b).unop.asHom ≫ (transferUnit θ e e').hom ≫ x ≫ θ.hom.app M := by
  rw [← Category.assoc, ← Category.assoc, transferUnit_comp_comm θ e e' hc₂ b]
  simp

variable {c₂} in
/-- The `B`-linear map `x ↦ u ≫ x ≫ θ_M` for the automorphism `u = transferUnit θ e e'`. -/
def transferMap (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁) :
    (coyonedaSections c₂).obj (H.obj M) ⟶ (coyonedaSections c₂).obj (H'.obj M) :=
  ModuleCat.ofHom (X := (coyonedaSections c₂).obj (H.obj M))
    (Y := (coyonedaSections c₂).obj (H'.obj M))
    { toFun := fun x ↦ (transferUnit θ e e').hom ≫ x ≫ θ.hom.app M
      map_add' := fun x y ↦
        (congrArg ((transferUnit θ e e').hom ≫ ·)
          (Preadditive.add_comp _ _ _ x y (θ.hom.app M))).trans
            (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun b x ↦ transferMap_smul_aux θ e e' hc₂ M b x }

omit [Preadditive C₁] [H.Additive] [H'.Additive] in
lemma transferMap_apply (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁)
    (x : (coyonedaSections c₂).obj (H.obj M)) :
    transferMap θ e e' hc₂ M x = (transferUnit θ e e').hom ≫ x ≫ θ.hom.app M :=
  rfl

variable (hH : ∀ a, e.inv ≫ H.map (c₁ a).unop.asHom = (c₂ (f a)).unop.asHom ≫ e.inv)
  (hH' : ∀ a, e'.inv ≫ H'.map (c₁ a).unop.asHom = (c₂ (f a)).unop.asHom ≫ e'.inv)

variable {c₂} in
lemma coyonedaSectionsMap_app_comp_transferMap
    (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁) :
    (coyonedaSectionsMap f c₁ c₂ H e hH).app M ≫
        (ModuleCat.restrictScalars f).map (transferMap θ e e' hc₂ M) =
      (coyonedaSectionsMap f c₁ c₂ H' e' hH').app M := by
  have aux (m : X₁ ⟶ M) :
      (transferUnit θ e e').hom ≫ (e.inv ≫ H.map m) ≫ θ.hom.app M = e'.inv ≫ H'.map m := by
    rw [Category.assoc, θ.hom.naturality]
    simp [transferUnit]
  ext m
  exact aux m

variable {c₂} in
/-- The comparison for `H'` is the comparison for `H` followed by `transferMap`. -/
lemma comparison_app_eq_comp (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁) :
    (coyonedaSectionsExtendScalarsComparison f c₁ c₂ H' e' hH').app M =
      (coyonedaSectionsExtendScalarsComparison f c₁ c₂ H e hH).app M ≫
        transferMap θ e e' hc₂ M := by
  change ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm _ =
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm _ ≫ _
  rw [← Adjunction.homEquiv_naturality_right_symm,
    coyonedaSectionsMap_app_comp_transferMap f c₁ θ e e' hH hH' hc₂ M]

omit [Preadditive C₁] [H.Additive] [H'.Additive] in
variable {c₂} in
lemma isIso_transferMap (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁) :
    IsIso (transferMap θ e e' hc₂ M) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hinj (x y : X₂ ⟶ H.obj M)
      (h : (transferUnit θ e e').hom ≫ x ≫ θ.hom.app M =
        (transferUnit θ e e').hom ≫ y ≫ θ.hom.app M) : x = y := by
    rw [cancel_epi, cancel_mono] at h
    exact h
  have hsurj (y : X₂ ⟶ H'.obj M) :
      (transferUnit θ e e').hom ≫ ((transferUnit θ e e').inv ≫ y ≫ θ.inv.app M) ≫
        θ.hom.app M = y := by
    simp
  exact ⟨fun x y h ↦ hinj x y h,
    fun y ↦ ⟨(transferUnit θ e e').inv ≫ y ≫ θ.inv.app M, hsurj y⟩⟩

include θ in
variable {c₂} in
/-- **Changing the functor.** For naturally isomorphic additive functors `H ≅ H'` and any two
identifications `e : H X₁ ≅ X₂`, `e' : H' X₁ ≅ X₂`, the comparison for `H'` is an isomorphism at
`M` as soon as the comparison for `H` is, provided that `B` acts on `X₂` through all its
endomorphisms. -/
lemma isIso_comparison_app_of_iso (hc₂ : Function.Surjective fun b ↦ (c₂ b).unop) (M : C₁)
    (h : IsIso ((coyonedaSectionsExtendScalarsComparison f c₁ c₂ H e hH).app M)) :
    IsIso ((coyonedaSectionsExtendScalarsComparison f c₁ c₂ H' e' hH').app M) := by
  have := isIso_transferMap θ e e' hc₂ M
  rw [comparison_app_eq_comp f c₁ θ e e' hH hH' hc₂ M]
  infer_instance

end Transfer

/-! ### Tensor products of sections over the unit -/

section TensorSections

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The biadditive map `(g, h) ↦ λ⁻¹ ≫ (g ⊗ h)` on sections over the unit. -/
def tensorSectionsBilin (X Y : C) : (𝟙_ C ⟶ X) →+ (𝟙_ C ⟶ Y) →+ (𝟙_ C ⟶ X ⊗ Y) :=
  AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk' (fun h ↦ (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h))
    fun h h' ↦ by rw [MonoidalPreadditive.tensor_add, Preadditive.comp_add])
    fun g g' ↦ AddMonoidHom.ext fun h ↦ by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, MonoidalPreadditive.add_tensor,
        Preadditive.comp_add]

/-- The map `Hom(𝟙, X) ⊗ Hom(𝟙, Y) ⟶ Hom(𝟙, X ⊗ Y)`, `g ⊗ h ↦ λ⁻¹ ≫ (g ⊗ h)`. -/
def tensorSectionsMap (X Y : C) : (𝟙_ C ⟶ X) ⊗[ℤ] (𝟙_ C ⟶ Y) →+ (𝟙_ C ⟶ X ⊗ Y) :=
  TensorProduct.liftAddHom (tensorSectionsBilin X Y) fun n g h ↦ by
    simp only [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply]

@[simp]
lemma tensorSectionsMap_tmul {X Y : C} (g : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ Y) :
    tensorSectionsMap X Y (g ⊗ₜ h) = (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

end TensorSections

/-! ### Sections over the unit under a monoidal functor to abelian groups -/

section MonoidalFunctor

open Functor.LaxMonoidal

/-- The inverse of the left unitor of abelian groups sends `m` to `1 ⊗ m`. -/
lemma leftUnitor_inv_hom_apply (M : AddCommGrpCat.{v}) (m : M) :
    (λ_ M).inv.hom m = (ULift.up 1 : ULift.{v} ℤ) ⊗ₜ[ℤ] m := by
  have h : (λ_ M).hom.hom ((ULift.up 1 : ULift.{v} ℤ) ⊗ₜ[ℤ] m) = m :=
    (AddCommGrpCat.MonoidalCategory.leftUnitor_hom_tmul M _ m).trans (one_zsmul m)
  exact (congrArg (λ_ M).inv.hom h.symm).trans
    (congrArg (fun f ↦ AddCommGrpCat.Hom.hom f ((ULift.up 1 : ULift.{v} ℤ) ⊗ₜ[ℤ] m))
      (Iso.hom_inv_id (λ_ M)))

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (F : C ⥤ AddCommGrpCat.{v}) [F.LaxMonoidal]

/-- The value `F(g)(1)` of a section `g` over the unit, where `1` is the image in `F(𝟙)` of
`1 ∈ ℤ` under the unit `ε` of `F`. -/
def evalSection [F.Additive] (X : C) : (𝟙_ C ⟶ X) →+ F.obj X where
  toFun g := (ε F ≫ F.map g).hom (ULift.up 1)
  map_zero' := by rw [F.map_zero, Limits.comp_zero]; rfl
  map_add' g h := by rw [F.map_add, Preadditive.comp_add]; rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The image under a lax monoidal functor of the tensor product of two sections over the unit. -/
lemma ε_comp_map_tensorSections {X Y : C} (g : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ Y) :
    ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h)) =
      (λ_ (𝟙_ AddCommGrpCat.{v})).inv ≫ ((ε F ≫ F.map g) ⊗ₘ (ε F ≫ F.map h)) ≫ Functor.LaxMonoidal.μ F X Y := by
  rw [F.map_comp, ← left_unitality_inv]
  simp only [Category.assoc]
  rw [← μ_natural, leftUnitor_inv_naturality_assoc, ← tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_def' (ε F) (ε F), Category.assoc]

omit [MonoidalPreadditive C] in
lemma evalSection_tensorSectionsMap_tmul [MonoidalPreadditive C] [F.Additive] {X Y : C}
    (g : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ Y) :
    evalSection F (X ⊗ Y) (tensorSectionsMap X Y (g ⊗ₜ h)) =
      (Functor.LaxMonoidal.μ F X Y).hom (evalSection F X g ⊗ₜ[ℤ] evalSection F Y h) := by
  rw [tensorSectionsMap_tmul]
  change (ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h))).hom (ULift.up 1) = _
  rw [ε_comp_map_tensorSections]
  have h1 := leftUnitor_inv_hom_apply (𝟙_ AddCommGrpCat.{v}) (ULift.up 1 : ULift.{v} ℤ)
  exact congrArg (fun z ↦ (Functor.LaxMonoidal.μ F X Y).hom
    (((ε F ≫ F.map g) ⊗ₘ (ε F ≫ F.map h)).hom z)) h1

/-- **Sections over the unit are monoidal.** If `F : C ⥤ Ab` is an additive monoidal functor
such that `g ↦ F(g)(1)` identifies the sections over the unit of every object `X` with `F(X)`,
then `Hom(𝟙, X) ⊗ Hom(𝟙, Y) ⟶ Hom(𝟙, X ⊗ Y)` is bijective. -/
theorem bijective_tensorSectionsMap [F.Additive] (hF : ∀ X : C, Function.Bijective (evalSection F X))
    [∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)] (X Y : C) :
    Function.Bijective (tensorSectionsMap X Y) := by
  let eX : (𝟙_ C ⟶ X) ≃ₗ[ℤ] F.obj X :=
    (AddEquiv.ofBijective (evalSection F X) (hF X)).toIntLinearEquiv
  let eY : (𝟙_ C ⟶ Y) ≃ₗ[ℤ] F.obj Y :=
    (AddEquiv.ofBijective (evalSection F Y) (hF Y)).toIntLinearEquiv
  have key (w : (𝟙_ C ⟶ X) ⊗[ℤ] (𝟙_ C ⟶ Y)) :
      evalSection F (X ⊗ Y) (tensorSectionsMap X Y w) =
        (Functor.LaxMonoidal.μ F X Y).hom (TensorProduct.congr eX eY w) := by
    induction w using TensorProduct.inductionOn with
    | tmul g h =>
      rw [TensorProduct.congr_tmul]
      exact evalSection_tensorSectionsMap_tmul F g h
    | add w w' hw hw' =>
      rw [map_add, map_add, hw, hw', map_add]
      exact (map_add (Functor.LaxMonoidal.μ F X Y).hom (TensorProduct.congr eX eY w)
        (TensorProduct.congr eX eY w')).symm
  have hμ : Function.Bijective (Functor.LaxMonoidal.μ F X Y).hom := ConcreteCategory.bijective_of_isIso (Functor.LaxMonoidal.μ F X Y)
  refine (Function.Bijective.of_comp_iff' (hF (X ⊗ Y)) _).1 ?_
  have h : (evalSection F (X ⊗ Y)) ∘ (tensorSectionsMap X Y) =
      (Functor.LaxMonoidal.μ F X Y).hom ∘ (TensorProduct.congr eX eY) := funext key
  rw [h]
  exact hμ.comp (TensorProduct.congr eX eY).bijective

end MonoidalFunctor

/-! ### Lifts from the regular module -/

section RegularLift

open Mod

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] {R : C} [MonObj R]

lemma regularLift_one_comp_hom {M : Mod C R} (m : regular R ⟶ M) :
    regularLift M (η[R] ≫ m.hom) = m :=
  regular_hom_ext (one_comp_regularLift _ _)

/-- A global section `t` of `R` followed by the lift of a section `x` of `M` is `t • x`. -/
lemma comp_regularLift_hom_eq_tensor (M : Mod C R) (t : 𝟙_ C ⟶ R) (x : 𝟙_ C ⟶ M.X) :
    t ≫ (regularLift M x).hom = (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ x) ≫ γ[R, M.X] := by
  change t ≫ (ρ_ R).inv ≫ R ◁ x ≫ γ[R, M.X] = _
  rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, MonoidalCategory.tensorHom_def,
    Category.assoc]

/-- The multiplication by a global section `r` of `R` followed by the lift of a section `m` of
`M` is the lift of `r • m`. -/
lemma regularLift_regular_comp (M : Mod C R) (r : 𝟙_ C ⟶ R) (m : 𝟙_ C ⟶ M.X) :
    regularLift (regular R) r ≫ regularLift M m =
      regularLift M ((λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ m) ≫ γ[R, M.X]) :=
  regular_hom_ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (regularLift M m).hom) (one_comp_regularLift_regular r)).trans
      ((comp_regularLift_hom_eq_tensor M r m).trans (one_comp_regularLift M _).symm)))

variable [Preadditive C] [MonoidalPreadditive C]

lemma regularLift_add (M : Mod C R) (x y : 𝟙_ C ⟶ M.X) :
    regularLift M (x + y) = regularLift M x + regularLift M y :=
  regular_hom_ext (by
    rw [one_comp_regularLift, Mod.add_hom]
    erw [Preadditive.comp_add, one_comp_regularLift, one_comp_regularLift])

lemma regularLift_zero (M : Mod C R) : regularLift M 0 = 0 :=
  regular_hom_ext (by
    rw [one_comp_regularLift, Mod.zero_hom]
    erw [Limits.comp_zero])

end RegularLift

/-! ### Scalars acting as global sections -/

section SectionScalar

open Mod

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {S : C} [MonObj S] [IsCommMonObj S]
  {B : Type w} [CommRing B] {c₂ : B →+* (End (regular S))ᵐᵒᵖ}
  (hc₂ : Function.Bijective fun b ↦ (c₂ b).unop)

/-- The scalar of `B` acting on the regular `S`-module as the multiplication by a global section
of `S`. -/
noncomputable def sectionScalar (s : Γ S) : B :=
  Function.surjInv hc₂.2 (regularEndRingHom s)

lemma unop_sectionScalar (s : Γ S) : (c₂ (sectionScalar hc₂ s)).unop = regularEndRingHom s :=
  Function.surjInv_eq hc₂.2 _

lemma sectionScalar_add (s t : Γ S) :
    sectionScalar hc₂ (s + t) = sectionScalar hc₂ s + sectionScalar hc₂ t :=
  hc₂.1 <| show (c₂ _).unop = (c₂ _).unop by
    rw [map_add, MulOpposite.unop_add, unop_sectionScalar, unop_sectionScalar,
      unop_sectionScalar, map_add]

lemma sectionScalar_mul (s t : Γ S) :
    sectionScalar hc₂ (s * t) = sectionScalar hc₂ s * sectionScalar hc₂ t :=
  hc₂.1 <| show (c₂ _).unop = (c₂ _).unop by
    rw [map_mul, MulOpposite.unop_mul, unop_sectionScalar, unop_sectionScalar,
      unop_sectionScalar, ← map_mul, mul_comm]

variable (c₂) in
/-- The global section `η ≫ b` of `S` by which a scalar `b` of `B` multiplies the regular
module. -/
def scalarSection (b : B) : 𝟙_ C ⟶ S :=
  η[S] ≫ (c₂ b).unop.asHom.hom

lemma sectionScalar_scalarSection (b : B) :
    sectionScalar hc₂ (Γ.ofHom (scalarSection c₂ b)) = b :=
  hc₂.1 <| show (c₂ _).unop = (c₂ _).unop by
    rw [unop_sectionScalar]
    exact End.ext (regular_hom_ext (by
      rw [regularEndRingHom_apply, Γ.hom_ofHom, one_comp_regularLift_regular]
      rfl))

lemma one_comp_unop_sectionScalar (s : 𝟙_ C ⟶ S) :
    η[S] ≫ (c₂ (sectionScalar hc₂ (Γ.ofHom s))).unop.asHom.hom = s := by
  rw [unop_sectionScalar, regularEndRingHom_apply, Γ.hom_ofHom]
  exact one_comp_regularLift_regular s

lemma scalarSection_sectionScalar (s : 𝟙_ C ⟶ S) :
    scalarSection c₂ (sectionScalar hc₂ (Γ.ofHom s)) = s :=
  one_comp_unop_sectionScalar hc₂ s

end SectionScalar

/-! ### Sections of an extension of scalars -/

section Main

open Mod

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
  [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] (χ : R ⟶ S) [IsMonHom χ]

/-- The identification `S ⊗_R R ≅ S` of the extension of scalars of the regular module. -/
noncomputable def regularIso : (extendScalars χ).obj (regular R) ≅ regular S :=
  extendScalarsObjRegularIso χ

/-- The projection `S ⊗ M ⟶ S ⊗_R M`. -/
noncomputable def extendProj (M : Mod C R) : S ⊗ M.X ⟶ ((extendScalars χ).obj M).X :=
  extendπ χ M

omit [MonoidalPreadditive C] [IsCommMonObj S] in
lemma extendProj_condition (M : Mod C R) :
    (S ◁ χ ≫ μ[S]) ▷ M.X ≫ extendProj χ M =
      ((α_ S R M.X).hom ≫ S ◁ γ[R, M.X]) ≫ extendProj χ M :=
  extendπ_condition χ M

/-- The projection `S ⊗ M ⟶ S ⊗_R M` is a coequalizer of the two actions of `R`. -/
noncomputable def isColimitExtendProj (M : Mod C R) :
    IsColimit (Cofork.ofπ (extendProj χ M) (extendProj_condition χ M)) :=
  isColimitExtendπ χ M

instance (M : Mod C R) : Epi (extendProj χ M) := by
  have := Cofork.IsColimit.epi (isColimitExtendProj χ M)
  exact this

omit [MonoidalPreadditive C] [IsCommMonObj S] in
lemma tensorHom_extendUnitHom_comp_smul {M : Mod C R} (t : 𝟙_ C ⟶ S) (y : 𝟙_ C ⟶ M.X) :
    (t ⊗ₘ (y ≫ extendUnitHom χ M)) ≫ γ[S, (extendScalarsObj χ M).X] =
      (t ⊗ₘ y) ≫ extendπ χ M := by
  rw [← tensorHom_comp_whiskerLeft, Category.assoc, whiskerLeft_extendUnitHom_smul']

variable {A B : Type w} [CommRing A] [CommRing B] (f : A →+* B)
  (c₁ : A →+* (End (regular R))ᵐᵒᵖ) {c₂ : B →+* (End (regular S))ᵐᵒᵖ}
  (hH : ∀ a, (regularIso χ).inv ≫ (extendScalars χ).map (c₁ a).unop.asHom =
    (c₂ (f a)).unop.asHom ≫ (regularIso χ).inv)

/-- The section `η ≫ m` over the unit of a morphism `m : R ⟶ M` from the regular module. -/
def homSection {M : Mod C R} (m : (coyonedaSections c₁).obj M) : 𝟙_ C ⟶ M.X :=
  η[R] ≫ Mod.Hom.hom m

omit [IsCommMonObj S] in
/-- Under `S ≅ S ⊗_R R`, the extension of scalars of `m : R ⟶ M` sends a global section `t` of
`S` to the image of `t ⊗ m(1)` in `S ⊗_R M`. -/
lemma comp_regularIso_inv_map_hom {M : Mod C R} (m : (coyonedaSections c₁).obj M)
    (t : 𝟙_ C ⟶ S) :
    t ≫ (regularIso χ).inv.hom ≫ ((extendScalars χ).map m).hom =
      tensorSectionsMap S M.X (t ⊗ₜ homSection c₁ m) ≫ extendProj χ M := by
  let y : 𝟙_ C ⟶ M.X := homSection c₁ m
  have h1 : (regularIso χ).inv ≫ (extendScalars χ).map m =
      regularLift ((extendScalars χ).obj M) (y ≫ extendUnitHom χ M) :=
    regular_hom_ext ((one_comp_extendScalarsObjRegularIso_inv_hom_assoc χ _).trans
      ((congrArg (η[R] ≫ ·) (extendUnitHom_naturality χ m)).trans
        ((Category.assoc _ _ _).symm.trans (one_comp_regularLift _ _).symm)))
  have h2 := comp_regularLift_hom_eq_tensor ((extendScalars χ).obj M) t (y ≫ extendUnitHom χ M)
  have h3 := tensorHom_extendUnitHom_comp_smul χ t y
  have h4 := tensorSectionsMap_tmul t y
  exact ((congrArg (fun y ↦ t ≫ Mod.Hom.hom y) h1).trans h2).trans
    ((congrArg ((λ_ (𝟙_ C)).inv ≫ ·) h3).trans
      ((congrArg (· ≫ extendπ χ M) h4).trans (Category.assoc _ _ _)).symm)

/-- The morphism `R ⟶ M` sending `1` to a section `x` of `M`, as an element of the `A`-module
`Hom(R, M)`. -/
abbrev liftSection (M : Mod C R) (x : 𝟙_ C ⟶ M.X) : (coyonedaSections c₁).obj M :=
  regularLift M x

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] in
lemma liftSection_add (M : Mod C R) (x y : 𝟙_ C ⟶ M.X) :
    liftSection c₁ M (x + y) = liftSection c₁ M x + liftSection c₁ M y :=
  regularLift_add M x y

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] in
lemma homSection_liftSection (M : Mod C R) (x : 𝟙_ C ⟶ M.X) :
    homSection c₁ (liftSection c₁ M x) = x :=
  one_comp_regularLift M x

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] in
lemma liftSection_homSection {M : Mod C R} (m : (coyonedaSections c₁).obj M) :
    liftSection c₁ M (homSection c₁ m) = m :=
  regularLift_one_comp_hom m

/-- A scalar of `B`, as an element of `B` viewed as an `A`-module through `f`. -/
abbrev restrictScalar (b : B) : (ModuleCat.restrictScalars f).obj (ModuleCat.of B B) :=
  b

include hH in
/-- A scalar `a` of `A` acting on `R` as a global section `r` maps to the scalar of `B` acting on
`S` as the global section `r ≫ χ`. -/
lemma map_eq_sectionScalar (hc₂ : Function.Bijective fun b ↦ (c₂ b).unop) (a : A)
    (r : 𝟙_ C ⟶ R) (ha : (c₁ a).unop = End.of (regularLift (regular R) r)) :
    f a = sectionScalar hc₂ (Γ.map χ (Γ.ofHom r)) := by
  apply hc₂.1
  change (c₂ (f a)).unop = (c₂ (sectionScalar hc₂ _)).unop
  rw [unop_sectionScalar]
  have h3 : (c₁ a).unop = regularEndRingHom (Γ.ofHom r) := by
    rw [ha, regularEndRingHom_apply, Γ.hom_ofHom]
  have h1 := hH a
  rw [h3] at h1
  have h2 := h1.symm.trans (extendScalarsObjRegularIso_inv_comp_map χ (Γ.ofHom r))
  exact End.ext ((cancel_mono _).1 h2)

variable (c₂) in
/-- The section `η ≫ y` over the unit of a morphism `y : S ⟶ N` from the regular module. -/
def unitSection (N : Mod C S) : (coyonedaSections c₂).obj N →+ (𝟙_ C ⟶ N.X) where
  toFun y := η[S] ≫ Mod.Hom.hom y
  map_zero' := by
    change η[S] ≫ (0 : regular S ⟶ N).hom = 0
    erw [Mod.zero_hom, Limits.comp_zero]
  map_add' y y' := by
    change η[S] ≫ (y + y' : regular S ⟶ N).hom = η[S] ≫ Mod.Hom.hom y + η[S] ≫ Mod.Hom.hom y'
    erw [Mod.add_hom, Preadditive.comp_add]

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj S] in
variable (c₂) in
lemma unitSection_injective (N : Mod C S) : Function.Injective (unitSection c₂ N) :=
  fun _ _ h ↦ regular_hom_ext h

omit [IsCommMonObj S] in
/-- The comparison sends `b ⊗ m` to the image of `b ⊗ m(1)` in `S ⊗_R M`. -/
lemma unitSection_comparison_tmul {M : Mod C R} (b : B) (m : (coyonedaSections c₁).obj M) :
    unitSection c₂ ((extendScalars χ).obj M)
      ((coyonedaSectionsExtendScalarsComparison f c₁ c₂ (extendScalars χ) (regularIso χ) hH).app
        M (restrictScalar f b ⊗ₜ[A] m)) =
      tensorSectionsMap S M.X (scalarSection c₂ b ⊗ₜ homSection c₁ m) ≫ extendProj χ M := by
  have h := ModuleCat.ExtendScalars.smul_tmul f b (1 : B) m
  rw [_root_.mul_one] at h
  have key : (coyonedaSectionsExtendScalarsComparison f c₁ c₂ (extendScalars χ) (regularIso χ)
      hH).app M (restrictScalar f b ⊗ₜ[A] m) =
        (c₂ b).unop.asHom ≫ (regularIso χ).inv ≫ (extendScalars χ).map m :=
    (congrArg (ConcreteCategory.hom ((coyonedaSectionsExtendScalarsComparison f c₁ c₂
      (extendScalars χ) (regularIso χ) hH).app M)) h.symm).trans
      ((map_smul _ b _).trans (congrArg ((c₂ b).unop.asHom ≫ ·)
        (coyonedaSectionsExtendScalarsComparison_app_one_tmul f c₁ c₂ (extendScalars χ)
          (regularIso χ) hH m)))
  have h5 := comp_regularIso_inv_map_hom χ c₁ m (scalarSection c₂ b)
  exact (congrArg (fun y ↦ η[S] ≫ Mod.Hom.hom y) key).trans
    ((Category.assoc _ _ _).symm.trans h5)

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] [IsCommMonObj S]
  [IsMonHom χ] in
lemma tensorSections_comp_actRight {M : Mod C R} (s : 𝟙_ C ⟶ S) (r : 𝟙_ C ⟶ R)
    (x : 𝟙_ C ⟶ M.X) :
    tensorSectionsMap (S ⊗ R) M.X (tensorSectionsMap S R (s ⊗ₜ r) ⊗ₜ x) ≫
        (S ◁ χ ≫ μ[S]) ▷ M.X =
      tensorSectionsMap S M.X (((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ (r ≫ χ)) ≫ μ[S]) ⊗ₜ x) := by
  simp only [tensorSectionsMap_tmul, Category.assoc, tensorHom_comp_whiskerRight,
    tensorHom_comp_whiskerLeft_assoc]

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [MonObj S] [IsCommMonObj R]
  [IsCommMonObj S] in
lemma tensorSections_comp_actLeft {M : Mod C R} (s : 𝟙_ C ⟶ S) (r : 𝟙_ C ⟶ R)
    (x : 𝟙_ C ⟶ M.X) :
    tensorSectionsMap (S ⊗ R) M.X (tensorSectionsMap S R (s ⊗ₜ r) ⊗ₜ x) ≫
        (α_ S R M.X).hom ≫ S ◁ γ[R, M.X] =
      tensorSectionsMap S M.X (s ⊗ₜ ((λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ x) ≫ γ[R, M.X])) := by
  simp only [tensorSectionsMap_tmul]
  monoidal

variable (hc₂ : Function.Bijective fun b ↦ (c₂ b).unop)

/-- The biadditive map `(s, x) ↦ s ⊗ (R ⟶ M, 1 ↦ x)`, the global section `s` of `S` acting as a
scalar of `B`. -/
def descBilin (M : Mod C R) :
    (𝟙_ C ⟶ S) →+ (𝟙_ C ⟶ M.X) →+
      (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) :=
  AddMonoidHom.mk' (fun s ↦ AddMonoidHom.mk'
    (fun x ↦ restrictScalar f (sectionScalar hc₂ (Γ.ofHom s)) ⊗ₜ[A] liftSection c₁ M x)
    (fun x y ↦ by
      rw [liftSection_add]
      exact TensorProduct.tmul_add _ _ _))
    (fun s s' ↦ AddMonoidHom.ext fun x ↦
      (congrArg (fun b : B ↦ restrictScalar f b ⊗ₜ[A] liftSection c₁ M x)
        (sectionScalar_add hc₂ (Γ.ofHom s) (Γ.ofHom s'))).trans
        (TensorProduct.add_tmul _ _ _))

/-- The additive map `Hom(𝟙, S) ⊗ Hom(𝟙, M) ⟶ B ⊗_A Hom(R, M)` induced by `descBilin`. -/
def descTensor (M : Mod C R) :
    (𝟙_ C ⟶ S) ⊗[ℤ] (𝟙_ C ⟶ M.X) →+
      (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) :=
  TensorProduct.liftAddHom (descBilin f c₁ hc₂ M) fun n g h ↦ by
    simp only [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply]

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] in
lemma descTensor_tmul (M : Mod C R) (s : 𝟙_ C ⟶ S) (x : 𝟙_ C ⟶ M.X) :
    descTensor f c₁ hc₂ M (s ⊗ₜ x) =
      restrictScalar f (sectionScalar hc₂ (Γ.ofHom s)) ⊗ₜ[A] liftSection c₁ M x :=
  TensorProduct.liftAddHom_tmul _ _ _ _

variable (hμ : ∀ X Y : C, Function.Bijective (tensorSectionsMap X Y))

/-- The additive map `Hom(𝟙, S ⊗ M) ⟶ B ⊗_A Hom(R, M)`, `s ⊗ x ↦ s ⊗ (1 ↦ x)`. -/
def descHom (M : Mod C R) :
    (𝟙_ C ⟶ S ⊗ M.X) →+ (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) :=
  (descTensor f c₁ hc₂ M).comp
    (AddEquiv.ofBijective (tensorSectionsMap S M.X) (hμ S M.X)).symm.toAddMonoidHom

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj R] in
lemma descHom_tensorSectionsMap (M : Mod C R) (w : (𝟙_ C ⟶ S) ⊗[ℤ] (𝟙_ C ⟶ M.X)) :
    descHom f c₁ hc₂ hμ M (tensorSectionsMap S M.X w) = descTensor f c₁ hc₂ M w := by
  exact congrArg (descTensor f c₁ hc₂ M)
    ((AddEquiv.ofBijective (tensorSectionsMap S M.X) (hμ S M.X)).symm_apply_apply w)

include hH in
/-- `descHom` coequalizes the two actions of `R` on `S ⊗ M`. -/
lemma descHom_coequalizes (hc₁ : ∀ t : regular R ⟶ regular R, ∃ a, (c₁ a).unop = .of t)
    (M : Mod C R) (u : 𝟙_ C ⟶ (S ⊗ R) ⊗ M.X) :
    descHom f c₁ hc₂ hμ M (u ≫ (S ◁ χ ≫ μ[S]) ▷ M.X) =
      descHom f c₁ hc₂ hμ M (u ≫ (α_ S R M.X).hom ≫ S ◁ γ[R, M.X]) := by
  obtain ⟨w, rfl⟩ := (hμ _ _).2 u
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' =>
    rw [map_add, Preadditive.add_comp, Preadditive.add_comp, map_add, map_add, hw, hw']
  | tmul v x =>
    obtain ⟨w', rfl⟩ := (hμ _ _).2 v
    induction w' using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, TensorProduct.add_tmul, map_add, Preadditive.add_comp, Preadditive.add_comp,
        map_add, map_add, h₁, h₂]
    | tmul s r =>
      obtain ⟨a, ha⟩ := hc₁ (regularLift (regular R) r)
      rw [tensorSections_comp_actRight, tensorSections_comp_actLeft, descHom_tensorSectionsMap,
        descHom_tensorSectionsMap, descTensor_tmul, descTensor_tmul]
      have hΓ : Γ.ofHom ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ (r ≫ χ)) ≫ μ[S]) =
          Γ.ofHom s * Γ.map χ (Γ.ofHom r) :=
        Γ.ext (by rw [Γ.mul_hom, Γ.map_hom, Γ.hom_ofHom, Γ.hom_ofHom, Γ.hom_ofHom])
      have hm : liftSection c₁ M ((λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ x) ≫ γ[R, M.X]) =
          a • liftSection c₁ M x :=
        (regularLift_regular_comp M r x).symm.trans
          ((congrArg (· ≫ regularLift M x) (congrArg End.asHom ha.symm)).trans
            (coyonedaSections_smul c₁ a _).symm)
      rw [hΓ, sectionScalar_mul, ← map_eq_sectionScalar χ f c₁ hH hc₂ a r ha, hm,
        ← TensorProduct.smul_tmul]
      exact congrArg (fun b : B ↦ restrictScalar f b ⊗ₜ[A] liftSection c₁ M x)
        (mul_comm (sectionScalar hc₂ (Γ.ofHom s)) (f a))

variable (C) in
/-- The sections over the unit, as abelian groups. -/
abbrev unitSections : C ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyonedaObj (𝟙_ C) ⋙ forget₂ (ModuleCat.{w} (End (𝟙_ C))ᵐᵒᵖ) AddCommGrpCat.{w}

variable [Projective (𝟙_ C)] (hc₁ : ∀ t : regular R ⟶ regular R, ∃ a, (c₁ a).unop = .of t)

include hH hc₁ in
/-- The additive map `Hom(𝟙, S ⊗_R M) ⟶ B ⊗_A Hom(R, M)` through which `descHom` factors: the
sections over the unit preserve the coequalizer `S ⊗ M ⟶ S ⊗_R M`, the unit being projective. -/
noncomputable def descSections (M : Mod C R) :
    (𝟙_ C ⟶ ((extendScalars χ).obj M).X) →+
      (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) :=
  (Cofork.IsColimit.desc
    (isColimitCoforkMapOfIsColimit (unitSections C) (extendProj_condition χ M)
      (isColimitExtendProj χ M))
    (AddCommGrpCat.ofHom (descHom f c₁ hc₂ hμ M))
    (AddCommGrpCat.ext fun u ↦ descHom_coequalizes χ f c₁ hH hc₂ hμ hc₁ M u)).hom

lemma descSections_comp_extendProj (M : Mod C R) (u : 𝟙_ C ⟶ S ⊗ M.X) :
    descSections χ f c₁ hH hc₂ hμ hc₁ M (u ≫ extendProj χ M) = descHom f c₁ hc₂ hμ M u :=
  ConcreteCategory.congr_hom (Cofork.IsColimit.π_desc'
    (isColimitCoforkMapOfIsColimit (unitSections C) (extendProj_condition χ M)
      (isColimitExtendProj χ M))
    (AddCommGrpCat.ofHom (descHom f c₁ hc₂ hμ M))
    (AddCommGrpCat.ext fun u ↦ descHom_coequalizes χ f c₁ hH hc₂ hμ hc₁ M u)) u

include hH hc₂ hμ hc₁ in
/-- **Sections over the unit commute with extension of scalars.** Let `C` be a braided monoidal
abelian category whose unit is projective and such that the sections over the unit are strictly
monoidal (`hμ`). Let `χ : R ⟶ S` be a morphism of commutative monoids in `C`, and let `A` act on
the regular `R`-module through all its endomorphisms (`hc₁`) and `B` on the regular `S`-module
through exactly its endomorphisms (`hc₂`), compatibly with `f : A →+* B` (`hH`). Then for every
`R`-module `M` the comparison `B ⊗_A Hom(R, M) ⟶ Hom(S, S ⊗_R M)` is an isomorphism. -/
theorem isIso_comparison_app (M : Mod C R) :
    IsIso ((coyonedaSectionsExtendScalarsComparison f c₁ c₂ (extendScalars χ)
      (regularIso χ) hH).app M) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let α := ConcreteCategory.hom ((coyonedaSectionsExtendScalarsComparison f c₁ c₂
    (extendScalars χ) (regularIso χ) hH).app M)
  let N := (extendScalars χ).obj M
  let Φ : (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) →+
      (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M) :=
    (descSections χ f c₁ hH hc₂ hμ hc₁ M).comp ((unitSection c₂ N).comp α.toAddMonoidHom)
  let Ψ : (𝟙_ C ⟶ S) ⊗[ℤ] (𝟙_ C ⟶ M.X) →+ (𝟙_ C ⟶ N.X) :=
    (unitSection c₂ N).comp (α.toAddMonoidHom.comp (descTensor f c₁ hc₂ M))
  have hz (z : (ModuleCat.extendScalars f).obj ((coyonedaSections c₁).obj M)) : Φ z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      have e1 := unitSection_comparison_tmul χ f c₁ hH b m
      have e2 := descSections_comp_extendProj χ f c₁ hH hc₂ hμ hc₁ M
        (tensorSectionsMap S M.X (scalarSection c₂ b ⊗ₜ homSection c₁ m))
      have e3 := descHom_tensorSectionsMap f c₁ hc₂ hμ M
        (scalarSection c₂ b ⊗ₜ homSection c₁ m)
      have e4 := descTensor_tmul f c₁ hc₂ M (scalarSection c₂ b) (homSection c₁ m)
      have e5 : restrictScalar f (sectionScalar hc₂ (Γ.ofHom (scalarSection c₂ b))) ⊗ₜ[A]
          liftSection c₁ M (homSection c₁ m) = restrictScalar f b ⊗ₜ[A] m :=
        congrArg₂ (fun (b : B) (m : (coyonedaSections c₁).obj M) ↦ restrictScalar f b ⊗ₜ[A] m)
          (sectionScalar_scalarSection hc₂ b) (liftSection_homSection c₁ m)
      exact (congrArg (descSections χ f c₁ hH hc₂ hμ hc₁ M) e1).trans
        (e2.trans (e3.trans (e4.trans e5)))
    | add z z' hz hz' => exact (map_add Φ z z').trans (congrArg₂ (· + ·) hz hz')
  have hw (w : (𝟙_ C ⟶ S) ⊗[ℤ] (𝟙_ C ⟶ M.X)) :
      Ψ w = tensorSectionsMap S M.X w ≫ extendProj χ M := by
    induction w using TensorProduct.inductionOn with
    | tmul s x =>
      have e1 := descTensor_tmul f c₁ hc₂ M s x
      have e2 := unitSection_comparison_tmul χ f c₁ hH (sectionScalar hc₂ (Γ.ofHom s))
        (liftSection c₁ M x)
      have e3 : scalarSection c₂ (sectionScalar hc₂ (Γ.ofHom s)) ⊗ₜ[ℤ]
          homSection c₁ (liftSection c₁ M x) = s ⊗ₜ[ℤ] x :=
        congrArg₂ (· ⊗ₜ[ℤ] ·) (scalarSection_sectionScalar hc₂ s) (homSection_liftSection c₁ M x)
      exact (congrArg (fun z ↦ unitSection c₂ N (α z)) e1).trans
        (e2.trans (congrArg (fun w ↦ tensorSectionsMap S M.X w ≫ extendProj χ M) e3))
    | add w w' hw hw' => rw [map_add, hw, hw', map_add, Preadditive.add_comp]
  refine ⟨fun z z' h ↦ ?_, fun y ↦ ?_⟩
  · exact (hz z).symm.trans
      ((congrArg (fun t ↦ descSections χ f c₁ hH hc₂ hμ hc₁ M (unitSection c₂ N t)) h).trans
        (hz z'))
  · obtain ⟨w, hw'⟩ := (hμ S M.X).2
      (Projective.factorThru (unitSection c₂ N y) (extendProj χ M))
    refine ⟨descTensor f c₁ hc₂ M w, unitSection_injective c₂ N ?_⟩
    exact (hw w).trans ((congrArg (· ≫ extendProj χ M) hw').trans
      (Projective.factorThru_comp _ _))

end Main

end Langlands.Sheaf.UnitSectionsExtendScalars
