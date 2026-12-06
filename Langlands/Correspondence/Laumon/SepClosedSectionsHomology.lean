import Langlands.Correspondence.Laumon.SchemeSectionsTransport
import Langlands.Correspondence.Laumon.PointUnitEnd
import Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.HomologyCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.SectionsGalois
import Langlands.Tactic.ExactOpaque
import Langlands.Tactic.OpaqueExpand

/-!
# Derived sections at a separably closed point and global sections of cohomology

Let `F` be a separably closed field, `x : Spec F ⟶ T` a morphism of schemes and `N` a complex on
`T` with `ℚ̄_ℓ`-coefficients. Morphisms `v : Lπ^*(Λ[-n]) ⟶ Lx^* N` out of the shifted unit on
`Spec F` correspond, through `Hⁿ`, to global sections `𝟙 ⟶ x^* Hⁿ(N)` of the pullback of the
`n`-th cohomology module (`sepClosedSectionsHomology`, bijective). For an endomorphism `σ` of
`Spec F` with `σ ≫ x = x`, this correspondence carries the canonical action
(`schemeSectionsTransport`) of `σ` to the pullback of global sections along `σ`
(`upperStarSectionMap`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] CategoryTheory.catToReflQuiver

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance 30000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

open Lean Meta Elab _root_.Lean.Elab.Tactic _root_.Langlands.Tactic in
/-- `exact_pullback_opaque [c₁, …] e` closes the goal with the proof `e`. The kernel checks `e`
against the goal in an auxiliary theorem whose parameters are the pullbacks of module objects,
the homology functors of derived categories, the derived functors, and every constant whose type
mentions one of them, after unfolding the constants `cᵢ`. -/
local elab "exact_pullback_opaque " "[" us:ident,* "] " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let unfoldNames ← us.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let e ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← g.getType)
  let expand := expandNamed unfoldNames
  let e' ← expand e
  let ty' ← expand ty
  let base := opaqueBase ++ #[``AlgebraicGeometry.ProEtale.CondensedRing.upperStar,
    ``DerivedCategory.homologyFunctor]
  let sel ← opaqueSelection base expand #[e', ty'] unfoldNames
  let proof ← applyWithOpaqueExpand sel expand e' ty'
  g.assign (mkExpectedPropHint proof (← inlineLetsAux ty))
  replaceMainGoal []

section Chase

/-! Diagram chases in an arbitrary category, applied below to derived and module categories.
They are stated for morphisms with explicit inverses rather than for isomorphisms, so that their
hypotheses match the components of natural isomorphisms syntactically. -/

variable {𝒞 : Type*} [Category 𝒞]

theorem functor_map_hom_inv_id_app {𝒟 ℰ : Type*} [Category 𝒟] [Category ℰ] {F G : 𝒟 ⥤ 𝒞}
    (α : F ≅ G) (X : 𝒟) (H : 𝒞 ⥤ ℰ) : H.map (α.hom.app X) ≫ H.map (α.inv.app X) = 𝟙 _ := by
  rw [← H.map_comp, Iso.hom_inv_id_app, H.map_id]

theorem functor_map_inv_hom_id_app {𝒟 ℰ : Type*} [Category 𝒟] [Category ℰ] {F G : 𝒟 ⥤ 𝒞}
    (α : F ≅ G) (X : 𝒟) (H : 𝒞 ⥤ ℰ) : H.map (α.inv.app X) ≫ H.map (α.hom.app X) = 𝟙 _ := by
  rw [← H.map_comp, Iso.inv_hom_id_app, H.map_id]

theorem functor_map_map_hom_inv_id {𝒟 ℰ : Type*} [Category 𝒟] [Category ℰ] {X Y : 𝒞}
    (ρ : X ≅ Y) (G : 𝒞 ⥤ 𝒟) (H : 𝒟 ⥤ ℰ) : H.map (G.map ρ.hom) ≫ H.map (G.map ρ.inv) = 𝟙 _ := by
  rw [← H.map_comp, ← G.map_comp, Iso.hom_inv_id, G.map_id, H.map_id]

theorem bijective_comp_right_of_inv {X Y Z : 𝒞} (e : Y ⟶ Z) (e' : Z ⟶ Y) (h₁ : e ≫ e' = 𝟙 _)
    (h₂ : e' ≫ e = 𝟙 _) : Function.Bijective (fun v : X ⟶ Y ↦ v ≫ e) :=
  Function.bijective_iff_has_inverse.2 ⟨fun w ↦ w ≫ e',
    fun v ↦ by simp only [Category.assoc, h₁, Category.comp_id],
    fun w ↦ by simp only [Category.assoc, h₂, Category.comp_id]⟩

theorem bijective_comp_left_of_inv {X Y Z : 𝒞} (e : X ⟶ Y) (e' : Y ⟶ X) (h₁ : e ≫ e' = 𝟙 _)
    (h₂ : e' ≫ e = 𝟙 _) : Function.Bijective (fun v : Y ⟶ Z ↦ e ≫ v) :=
  Function.bijective_iff_has_inverse.2 ⟨fun w ↦ e' ≫ w,
    fun v ↦ by simp only [reassoc_of% h₂],
    fun w ↦ by simp only [reassoc_of% h₁]⟩

theorem inv_comp_eq_of_hom_comp_eq {P Q R S₁ S₂ S₃ : 𝒞} (a : P ⟶ Q) (c : Q ⟶ R) (c' : R ⟶ Q)
    (e₁ : P ⟶ S₁) (e₁' : S₁ ⟶ P) (e₂ : S₁ ⟶ S₂) (e₂' : S₂ ⟶ S₁) (e₃ : S₂ ⟶ S₃)
    (e₃' : S₃ ⟶ S₂) (b : S₃ ⟶ R) (hc : c ≫ c' = 𝟙 _) (h₁ : e₁' ≫ e₁ = 𝟙 _)
    (h₂ : e₂' ≫ e₂ = 𝟙 _) (h₃ : e₃' ≫ e₃ = 𝟙 _) (h : a ≫ c = e₁ ≫ e₂ ≫ e₃ ≫ b) :
    b ≫ c' = e₃' ≫ e₂' ≫ e₁' ≫ a := by
  have hb : b = e₃' ≫ e₂' ≫ e₁' ≫ a ≫ c := by
    rw [h, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]
  rw [hb]
  simp only [Category.assoc, hc, Category.comp_id]

theorem inv_eq_of_hom_comp_eq {P Q R : 𝒞} (a : P ⟶ Q) (c : Q ⟶ R) (c' : R ⟶ Q) (k : P ⟶ R)
    (k' : R ⟶ P) (hc : c ≫ c' = 𝟙 _) (hk : k' ≫ k = 𝟙 _) (h : a ≫ c = k) : c' = k' ≫ a := by
  rw [← Category.id_comp c', ← hk, ← h]
  simp only [Category.assoc, hc, Category.comp_id]

theorem app_obj_unit_eq_of_εIso {𝒟 : Type*} [Category 𝒟] (G : 𝒞 ⥤ 𝒟) (S : 𝒟 ⥤ 𝒟)
    (GS : 𝒞 ⥤ 𝒟) (τ : 𝟭 𝒟 ⟶ S) (η : GS ≅ G) (κ : GS ≅ G ⋙ S) {U : 𝒞} {U' : 𝒟}
    (εG : U' ≅ G.obj U) (εS : U' ⟶ S.obj U') (hτ : τ.app U' = εS)
    (hε : εG.hom = εS ≫ S.map εG.hom ≫ κ.inv.app U ≫ η.hom.app U) :
    τ.app (G.obj U) = η.inv.app U ≫ κ.hom.app U := by
  have hn := τ.naturality εG.hom
  rw [Functor.id_map, hτ] at hn
  rw [← cancel_epi εG.hom, hn]
  conv_rhs => rw [hε]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  exact congrArg (εS ≫ ·) (Category.comp_id _).symm

theorem app_obj_eq_of_iso {𝒟 : Type*} [Category 𝒟] (G : 𝒞 ⥤ 𝒟) (S : 𝒟 ⥤ 𝒟) (GS : 𝒞 ⥤ 𝒟)
    (τ : 𝟭 𝒟 ⟶ S) (ηi : G ⟶ GS) (κh : GS ⟶ G ⋙ S) {N U : 𝒞} (ρ : N ≅ U)
    (hU : τ.app (G.obj U) = ηi.app U ≫ κh.app U) : τ.app (G.obj N) = ηi.app N ≫ κh.app N := by
  rw [← cancel_mono (S.map (G.map ρ.hom))]
  have h₁ := τ.naturality (G.map ρ.hom)
  have h₂ := ηi.naturality ρ.hom
  have h₃ := κh.naturality ρ.hom
  rw [Functor.id_map, hU] at h₁
  rw [Functor.comp_map] at h₃
  rw [← h₁, reassoc_of% h₂, h₃, Category.assoc]

theorem eq_app_comp_of_hom_comp_eq (S : 𝒞 ⥤ 𝒞) (τ : 𝟭 𝒞 ⟶ S) {a b z s₁ : 𝒞} (e : a ⟶ b)
    (e' : b ⟶ a) (he : e' ≫ e = 𝟙 _) (x : b ⟶ z) (w : S.obj b ⟶ z) (p₁ : a ⟶ s₁)
    (p₂ : s₁ ⟶ S.obj a) (hA : e ≫ x = p₁ ≫ p₂ ≫ S.map e ≫ w) (hC : τ.app a = p₁ ≫ p₂) :
    x = τ.app b ≫ w := by
  have hN := τ.naturality e
  rw [Functor.id_map] at hN
  have key : e ≫ x = e ≫ τ.app b ≫ w := by
    rw [hA, reassoc_of% hN, hC, Category.assoc]
  rw [← Category.id_comp x, ← he, Category.assoc, key, reassoc_of% he]

theorem comp_map_comp_eq_comp_app (S : 𝒞 ⥤ 𝒞) (τ : 𝟭 𝒞 ⟶ S) {P Q R : 𝒞} (v : P ⟶ Q)
    (c : P ⟶ S.obj P) (r : S.obj Q ⟶ R) (hc : c = τ.app P) :
    (c ≫ S.map v) ≫ r = v ≫ τ.app Q ≫ r := by
  have hN := τ.naturality v
  rw [Functor.id_map] at hN
  rw [hc, ← hN, Category.assoc]

theorem hom_comp_eq_of_app_chase (S : 𝒞 ⥤ 𝒞) (τ : 𝟭 𝒞 ⟶ S) {A P' Q B₁ : 𝒞} (a : A ⟶ P')
    (a' : P' ⟶ A) (ha : a ≫ a' = 𝟙 _) (bc : P' ⟶ P') (b : P' ⟶ Q) (c : Q ⟶ P')
    (s : S.obj P' ⟶ Q) (q₁ : S.obj A ⟶ B₁) (q₂ : B₁ ⟶ A) (hbc : bc = b ≫ c)
    (hB : b = τ.app P' ≫ s) (hA : s ≫ c = S.map a' ≫ q₁ ≫ q₂ ≫ a) :
    a ≫ bc = (τ.app A ≫ q₁ ≫ q₂) ≫ a := by
  have hN := τ.naturality a
  rw [Functor.id_map] at hN
  have hS : S.map a ≫ S.map a' = 𝟙 _ := by rw [← S.map_comp, ha, S.map_id]
  rw [hbc, hB]
  simp only [Category.assoc]
  rw [hA, reassoc_of% hN, reassoc_of% hS]

theorem comp_inv_eq_comp_of_hom_comp_eq {U U' A P' : 𝒞} (i : U ⟶ U') (hv : U' ⟶ P')
    (g : P' ⟶ P') (W : A ⟶ A) (a : A ⟶ P') (a' : P' ⟶ A) (ha : a ≫ a' = 𝟙 _)
    (ha' : a' ≫ a = 𝟙 _) (y : U' ⟶ P') (hy : y = hv ≫ g) (hG : a ≫ g = W ≫ a) :
    i ≫ y ≫ a' = (i ≫ hv ≫ a') ≫ W := by
  have e : g ≫ a' = a' ≫ W := by
    rw [← Category.id_comp (g ≫ a'), ← ha', Category.assoc, reassoc_of% hG, ha,
      Category.comp_id]
  rw [hy]
  simp only [Category.assoc, e]

end Chase

section Coherence

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y Z : Scheme.{u}}

/-- The commutation of derived pullback with `Hⁿ` is compatible with the composition isomorphism
transported along an equation `f ≫ g = fg`. -/
theorem leftDerivedUpperStarHomologyIso_compOfEq_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z}
    (h : f ≫ g = fg) (n : ℤ) (M : DΛ[Λ, Z]) :
    (leftDerivedUpperStarHomologyIso Λ fg n).hom.app M ≫
        (DerivedCategory.homologyFunctor _ n).map ((leftDerivedUpperStarCompOfEq Λ h).hom.app M) =
      (upperStarEqToIso Λ h).inv.app ((DerivedCategory.homologyFunctor _ n).obj M) ≫
        (upperStarComp Λ f g).hom.app ((DerivedCategory.homologyFunctor _ n).obj M) ≫
          (f)^*⟦Λ⟧.map ((leftDerivedUpperStarHomologyIso Λ g n).hom.app M) ≫
            (leftDerivedUpperStarHomologyIso Λ f n).hom.app (L((g)^*⟦Λ⟧).obj M) := by
  subst h
  exact (leftDerivedUpperStarHomologyIso_comp_hom_app Λ f g n M).trans (Category.id_comp _).symm

/-- The inverse form of `leftDerivedUpperStarHomologyIso_compOfEq_hom_app`. -/
theorem homologyFunctor_map_compOfEq_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z}
    (h : f ≫ g = fg) (n : ℤ) (M : DΛ[Λ, Z]) :
    (leftDerivedUpperStarHomologyIso Λ f n).hom.app (L((g)^*⟦Λ⟧).obj M) ≫
        (DerivedCategory.homologyFunctor _ n).map ((leftDerivedUpperStarCompOfEq Λ h).inv.app M) =
      (f)^*⟦Λ⟧.map ((leftDerivedUpperStarHomologyIso Λ g n).inv.app M) ≫
        (upperStarComp Λ f g).inv.app ((DerivedCategory.homologyFunctor _ n).obj M) ≫
          (upperStarEqToIso Λ h).hom.app ((DerivedCategory.homologyFunctor _ n).obj M) ≫
            (leftDerivedUpperStarHomologyIso Λ fg n).hom.app M := by
  have e := inv_comp_eq_of_hom_comp_eq _ _ _ _ _ _ _ _ _ _
    (functor_map_hom_inv_id_app (leftDerivedUpperStarCompOfEq Λ h) M
      (DerivedCategory.homologyFunctor _ n))
    ((upperStarEqToIso Λ h).hom_inv_id_app _) ((upperStarComp Λ f g).inv_hom_id_app _)
    (functor_map_inv_hom_id_app (leftDerivedUpperStarHomologyIso Λ g n) M (f)^*⟦Λ⟧)
    (leftDerivedUpperStarHomologyIso_compOfEq_hom_app Λ f g h n M)
  exact e

/-- For `ι : I ≅ 𝟭`, `Hⁿ` of the inverse of the induced isomorphism `L(I) ≅ 𝟭` is `ι⁻¹` followed
by the commutation of `L(I)` with `Hⁿ`. -/
theorem homologyFunctor_map_leftDerivedFunctorIdIso_inv_app (σ : X ⟶ X) (κ : (σ)^*⟦Λ⟧ ≅ 𝟭 _)
    (n : ℤ) (P : DΛ[Λ, X]) :
    (DerivedCategory.homologyFunctor _ n).map ((Functor.leftDerivedFunctorIdIso κ).inv.app P) =
      κ.inv.app ((DerivedCategory.homologyFunctor _ n).obj P) ≫
        (leftDerivedUpperStarHomologyIso Λ σ n).hom.app P := by
  have e := inv_eq_of_hom_comp_eq _ _ _ _ _
    (functor_map_hom_inv_id_app (Functor.leftDerivedFunctorIdIso κ) P
      (DerivedCategory.homologyFunctor _ n))
    (κ.inv_hom_id_app _) (leftDerivedUpperStarHomologyIso_hom_app_idIso Λ σ κ n P)
  exact e

/-- The unit comparison of the pullback along `fg`, transported along `f ≫ g = fg`. -/
theorem εIso_hom_comp_upperStarEqToIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z}
    (h : f ≫ g = fg) :
    (Functor.Monoidal.εIso (fg)^*⟦Λ⟧).hom =
      (Functor.Monoidal.εIso (f)^*⟦Λ⟧).hom ≫ (f)^*⟦Λ⟧.map (Functor.Monoidal.εIso (g)^*⟦Λ⟧).hom ≫
        (upperStarComp Λ f g).inv.app _ ≫ (upperStarEqToIso Λ h).hom.app _ := by
  subst h
  rw [upperStarEqToIso_hom_app, eqToHom_refl, Category.comp_id]
  exact εIso_hom_comp Λ f g

end Coherence

section SepClosed

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable {F : Type u} [Field F] [IsSepClosed F] {T : Scheme.{u}}

local notation "τ[" σ "]" => CondensedRing.upperStarIsoIdOfIsSepClosed Λℓ σ

/-- Over a separably closed point, the trivialization `σ^* ≅ 𝟭` is, on the pullback of the
unit, the composition isomorphism transported along `σ ≫ g = g`. -/
theorem upperStarIsoIdOfIsSepClosed_inv_app_upperStar_unit (σ : Spec (.of F) ⟶ Spec (.of F))
    (g : Spec (.of F) ⟶ T) (h : σ ≫ g = g) :
    (τ[σ]).inv.app ((g)^*⟦Λℓ⟧.obj 𝟙ₘ) =
      (upperStarEqToIso Λℓ h).inv.app 𝟙ₘ ≫ (upperStarComp Λℓ σ g).hom.app 𝟙ₘ := by
  exact_pullback_opaque [] (app_obj_unit_eq_of_εIso (g)^*⟦Λℓ⟧ (σ)^*⟦Λℓ⟧ (σ ≫ g)^*⟦Λℓ⟧
    (τ[σ]).inv (upperStarEqToIso Λℓ h) (upperStarComp Λℓ σ g) (Functor.Monoidal.εIso (g)^*⟦Λℓ⟧) _
    (CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit ℓ σ)
    (εIso_hom_comp_upperStarEqToIso_hom Λℓ σ g h))

/-- Over a separably closed point, the trivialization `σ^* ≅ 𝟭` is, on the pullback of a module
isomorphic to the unit, the composition isomorphism transported along `σ ≫ g = g`. -/
theorem upperStarIsoIdOfIsSepClosed_inv_app_upperStar (σ : Spec (.of F) ⟶ Spec (.of F))
    (g : Spec (.of F) ⟶ T) (h : σ ≫ g = g)
    {N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λℓ T)}
    (ρ : N ≅ 𝟙ₘ) :
    (τ[σ]).inv.app ((g)^*⟦Λℓ⟧.obj N) =
      (upperStarEqToIso Λℓ h).inv.app N ≫ (upperStarComp Λℓ σ g).hom.app N := by
  exact_pullback_opaque [] (app_obj_eq_of_iso (g)^*⟦Λℓ⟧ (σ)^*⟦Λℓ⟧ (σ ≫ g)^*⟦Λℓ⟧ (τ[σ]).inv
    (upperStarEqToIso Λℓ h).inv (upperStarComp Λℓ σ g).hom ρ
    (upperStarIsoIdOfIsSepClosed_inv_app_upperStar_unit ℓ σ g h))

variable (x : Spec (.of F) ⟶ T) (n : ℤ)

/-- The identification of morphisms `v : Lπ^*(Λ[-n]) ⟶ Lx^* N` on a separably closed point with
global sections of `x^* Hⁿ(N)`: apply `Hⁿ`, identify `Hⁿ(Lπ^*(Λ[-n]))` with the unit, and
commute `Hⁿ` with the derived pullback. -/
def sepClosedSectionsHomology (N : DΛ[Λℓ, T])
    (v : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    𝟙ₘ ⟶ (x)^*⟦Λℓ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj N) :=
  (homologyPointUnitIso (F := F) Λℓ n).inv ≫ (DerivedCategory.homologyFunctor _ n).map v ≫
    (leftDerivedUpperStarHomologyIso Λℓ x n).inv.app N

/-- `sepClosedSectionsHomology` is bijective. -/
theorem bijective_sepClosedSectionsHomology (N : DΛ[Λℓ, T]) :
    Function.Bijective (sepClosedSectionsHomology ℓ x n N) := by
  have h₁ := homologyFunctor_map_bijective_pointUnit (F := F) Λℓ n (L((x)^*⟦Λℓ⟧).obj N)
  have e := (bijective_comp_left_of_inv (homologyPointUnitIso (F := F) Λℓ n).inv
    (homologyPointUnitIso (F := F) Λℓ n).hom (homologyPointUnitIso (F := F) Λℓ n).inv_hom_id
    (homologyPointUnitIso (F := F) Λℓ n).hom_inv_id).comp
    ((bijective_comp_right_of_inv ((leftDerivedUpperStarHomologyIso Λℓ x n).inv.app N)
      ((leftDerivedUpperStarHomologyIso Λℓ x n).hom.app N)
      ((leftDerivedUpperStarHomologyIso Λℓ x n).inv_hom_id_app N)
      ((leftDerivedUpperStarHomologyIso Λℓ x n).hom_inv_id_app N)).comp h₁)
  exact e

/-- On the shifted unit of a separably closed point, the composition isomorphism along
`σ ≫ π = π` is the trivialization of `Lσ^*` induced by `σ^* ≅ 𝟭`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_specZUnitShift (σ : Spec (.of F) ⟶ Spec (.of F)) :
    (leftDerivedUpperStarCompOfEq Λℓ (comp_toSpecZ σ)).hom.app (specZUnitShift Λℓ n) =
      (Functor.leftDerivedFunctorIdIso τ[σ]).inv.app
        (L((toSpecZ (Spec (.of F)))^*⟦Λℓ⟧).obj (specZUnitShift Λℓ n)) := by
  refine (homologyFunctor_map_bijective_pointUnit (F := F) Λℓ n _).1 ?_
  show (DerivedCategory.homologyFunctor _ n).map _ = (DerivedCategory.homologyFunctor _ n).map _
  refine Eq.trans ?_ (homologyFunctor_map_leftDerivedFunctorIdIso_inv_app Λℓ σ τ[σ] n
    (L((toSpecZ (Spec (.of F)))^*⟦Λℓ⟧).obj (specZUnitShift Λℓ n))).symm
  let ρ : (DerivedCategory.homologyFunctor _ n).obj (specZUnitShift Λℓ n) ≅ 𝟙ₘ :=
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (-n) n 0 (neg_add_cancel n)).app _ ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
  have e := eq_app_comp_of_hom_comp_eq (σ)^*⟦Λℓ⟧ (τ[σ]).inv
    (a := (toSpecZ (Spec (.of F)))^*⟦Λℓ⟧.obj
      ((DerivedCategory.homologyFunctor _ n).obj (specZUnitShift Λℓ n)))
    (b := (DerivedCategory.homologyFunctor _ n).obj
      (L((toSpecZ (Spec (.of F)))^*⟦Λℓ⟧).obj (specZUnitShift Λℓ n)))
    ((leftDerivedUpperStarHomologyIso Λℓ (toSpecZ (Spec (.of F))) n).hom.app
      (specZUnitShift Λℓ n))
    ((leftDerivedUpperStarHomologyIso Λℓ (toSpecZ (Spec (.of F))) n).inv.app
      (specZUnitShift Λℓ n))
    ((leftDerivedUpperStarHomologyIso Λℓ (toSpecZ (Spec (.of F))) n).inv_hom_id_app
      (specZUnitShift Λℓ n)) _ _ _ _
    (leftDerivedUpperStarHomologyIso_compOfEq_hom_app Λℓ σ (toSpecZ (Spec (.of F)))
      (comp_toSpecZ σ) n (specZUnitShift Λℓ n))
    (upperStarIsoIdOfIsSepClosed_inv_app_upperStar ℓ σ (toSpecZ (Spec (.of F))) (comp_toSpecZ σ)
      ρ)
  exact_opaque [DerivedCategory.homologyFunctor,
    AlgebraicGeometry.ProEtale.CondensedRing.upperStarIsoIdOfIsSepClosed,
    CategoryTheory.Functor.leftDerivedFunctorIdIso,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarHomologyIso,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] e

/-- On a separably closed point, the transport along `σ` with `σ ≫ x = x` is postcomposition with
the trivialization of `Lσ^*` followed by the composition isomorphism. -/
theorem schemeSectionsTransport_eq_comp (N : DΛ[Λℓ, T]) (σ : Spec (.of F) ⟶ Spec (.of F))
    (h : σ ≫ x = x) (v : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    schemeSectionsTransport Λℓ σ h n v =
      v ≫ (Functor.leftDerivedFunctorIdIso τ[σ]).inv.app (L((x)^*⟦Λℓ⟧).obj N) ≫
        (leftDerivedUpperStarCompOfEq Λℓ h).inv.app N := by
  have e := comp_map_comp_eq_comp_app L((σ)^*⟦Λℓ⟧) (Functor.leftDerivedFunctorIdIso τ[σ]).inv
    (P := L((toSpecZ (Spec (.of F)))^*⟦Λℓ⟧).obj (specZUnitShift Λℓ n)) v _
    ((leftDerivedUpperStarCompOfEq Λℓ h).inv.app N)
    (leftDerivedUpperStarCompOfEq_hom_app_specZUnitShift ℓ n σ)
  exact e

/-- `Hⁿ` carries the endomorphism `Lx^* N ⟶ Lσ^* Lx^* N ≅ Lx^* N` to the endomorphism
`x^* Hⁿ N ⟶ σ^* x^* Hⁿ N ≅ x^* Hⁿ N`. -/
theorem homologyIso_hom_app_comp_map_galois (N : DΛ[Λℓ, T])
    (σ : Spec (.of F) ⟶ Spec (.of F)) (h : σ ≫ x = x) :
    (leftDerivedUpperStarHomologyIso Λℓ x n).hom.app N ≫
        (DerivedCategory.homologyFunctor _ n).map
          ((Functor.leftDerivedFunctorIdIso τ[σ]).inv.app (L((x)^*⟦Λℓ⟧).obj N) ≫
            (leftDerivedUpperStarCompOfEq Λℓ h).inv.app N) =
      ((τ[σ]).inv.app ((x)^*⟦Λℓ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj N)) ≫
        (upperStarComp Λℓ σ x).inv.app ((DerivedCategory.homologyFunctor _ n).obj N) ≫
          (upperStarEqToIso Λℓ h).hom.app ((DerivedCategory.homologyFunctor _ n).obj N)) ≫
        (leftDerivedUpperStarHomologyIso Λℓ x n).hom.app N := by
  exact_pullback_opaque [] (hom_comp_eq_of_app_chase (σ)^*⟦Λℓ⟧ (τ[σ]).inv
    (A := (x)^*⟦Λℓ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj N))
    (P' := (DerivedCategory.homologyFunctor _ n).obj (L((x)^*⟦Λℓ⟧).obj N))
    ((leftDerivedUpperStarHomologyIso Λℓ x n).hom.app N)
    ((leftDerivedUpperStarHomologyIso Λℓ x n).inv.app N)
    ((leftDerivedUpperStarHomologyIso Λℓ x n).hom_inv_id_app N) _ _ _ _ _ _
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _)
    (homologyFunctor_map_leftDerivedFunctorIdIso_inv_app Λℓ σ τ[σ] n (L((x)^*⟦Λℓ⟧).obj N))
    (homologyFunctor_map_compOfEq_inv_app Λℓ σ x h n N))

/-- **Equivariance.** `sepClosedSectionsHomology` carries the transport along an endomorphism `σ`
of the point with `σ ≫ x = x` to the pullback of global sections along `σ`. -/
theorem sepClosedSectionsHomology_transport (N : DΛ[Λℓ, T])
    (σ : Spec (.of F) ⟶ Spec (.of F)) (h : σ ≫ x = x)
    (v : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    sepClosedSectionsHomology ℓ x n N (schemeSectionsTransport Λℓ σ h n v) =
      upperStarSectionMap Λℓ σ h ((DerivedCategory.homologyFunctor _ n).obj N)
        (sepClosedSectionsHomology ℓ x n N v) := by
  have e₁ := schemeSectionsTransport_eq_comp ℓ x n N σ h v
  have e₂ := comp_inv_eq_comp_of_hom_comp_eq (homologyPointUnitIso (F := F) Λℓ n).inv
    ((DerivedCategory.homologyFunctor _ n).map v) _ _ _ _
    ((leftDerivedUpperStarHomologyIso Λℓ x n).hom_inv_id_app N)
    ((leftDerivedUpperStarHomologyIso Λℓ x n).inv_hom_id_app N) _
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _)
    (homologyIso_hom_app_comp_map_galois ℓ x n N σ h)
  have e₃ := CondensedRing.comp_inv_app_comp_upperStarComp_inv_app_eq_upperStarSectionMap ℓ σ x h
    τ[σ] (CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit ℓ σ) _
    (sepClosedSectionsHomology ℓ x n N v)
  rw [e₁]
  exact e₂.trans e₃

end SepClosed

end Langlands.Henniart.Laumon
