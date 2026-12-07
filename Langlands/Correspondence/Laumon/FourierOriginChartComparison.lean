import Langlands.Correspondence.Laumon.OriginGenericMonodromy
import Langlands.Correspondence.Laumon.FourierOriginTraitStalk
import Langlands.Correspondence.Laumon.FourierOriginCyclesReduction
import Langlands.Tactic.ApplyUnchecked
import Langlands.Tactic.ApplySyntactic

/-!
# The finite-chart comparison at the origin of the Fourier transform

This file proves `FourierOriginFiniteChartComparisonStatement`, the finite-chart comparison of
Laumon (1987), (2.3.2.1) (iii), for the system of maps `chartConeMaps` on the finite chart.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Lisse

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Degree zero of a lisse sheaf on the generic point of the origin trait, viewed as a complex
concentrated in degree zero, is its condensed model. -/
def originLisseInputHomologyIso :
    originLisseInput k ℓ ⋙ DerivedCategory.homologyFunctor _ 0 ≅
      (adicLisseSheaf ℓ (puncturedEnd k FourierEnd.zero)).ι ⋙
        (adicSheafEquivCondensedMod ℓ (puncturedEnd k FourierEnd.zero)).functor :=
  NatIso.ofComponents
    (fun G => (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app
      ((adicSheafEquivCondensedMod ℓ (puncturedEnd k FourierEnd.zero)).functor.obj G.obj))
    (fun f => (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.naturality
      ((adicSheafEquivCondensedMod ℓ (puncturedEnd k FourierEnd.zero)).functor.map f.hom))


/-- The naturality square of `originLisseInputHomologyIso` at a morphism `f`. -/
theorem originLisseInputHomologyIso_comm {G G' : LocalFourierEndLisse k ℓ .zero} (f : G ⟶ G') :
    ((originLisseInputHomologyIso k ℓ).app G).hom ≫
        (adicSheafEquivCondensedMod ℓ (puncturedEnd k FourierEnd.zero)).functor.map f.hom =
      (DerivedCategory.homologyFunctor _ 0).map ((originLisseInput k ℓ).map f) ≫
        ((originLisseInputHomologyIso k ℓ).app G').hom :=
  ((originLisseInputHomologyIso k ℓ).hom.naturality f).symm

end Lisse

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

set_option hygiene false in
local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
set_option hygiene false in
local notation "T₀" => endTrait k FourierEnd.zero
set_option hygiene false in
local notation "b₀" => endTraitToChart k FourierEnd.zero
set_option hygiene false in
local notation "A₀" => (fourierLine k).left
set_option hygiene false in
local notation "H" =>
  DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)))
set_option hygiene false in
local notation "TGF" => traitGenericFibreFunctor (k := k) (Profinite.padicAlgClRingObj ℓ)
set_option hygiene false in
local notation "Fourier" => boundedConstructibleArithmeticFourier k ℓ ψ
set_option hygiene false in
local notation "S" => chartConeMaps (ι := endStrictRingHom k) (finiteFourierOriginChart k)

variable (k) in
/-- The restriction of bounded constructible complexes on the line to the origin trait. -/
def originTraitRestriction : Dᵇc(A₀)⟦Λℓ⟧ ⥤ Dᵇc(T₀)⟦Λℓ⟧ :=
  (boundedConstructible _).lift ((boundedConstructible _).ι ⋙ L((b₀)^*⟦Λℓ⟧))
    (fun K => boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λℓ b₀ K.obj K.property)

variable (k) in
/-- Degree `0` of the geometric generic fibre of the shifted arithmetic specialization cone is
degree `-1` of the identity-chart vanishing stalk. -/
def originShiftedConeStalkIso :
    originShiftedGenericCone k ℓ ⋙ TGF ⋙ H 0 ≅
      (boundedConstructible _).ι ⋙ L((b₀)^*⟦Λℓ⟧) ⋙ traitVanishingStalkFunctor Λℓ ⋙ H (-1) :=
  isoWhiskerLeft (localFourierSourceRestriction ℓ .zeroInfinity ⋙
      traitSpecializationGenericConeFunctor (k := k) Λℓ)
    (traitGenericFibreCohomologyShiftIso Λℓ (-1) 0 (-1) (by norm_num)) ≪≫
  isoWhiskerLeft (originTraitRestriction k ℓ)
    (isoWhiskerRight (traitGenericConeStalkIso (k := k) ℓ) (H (-1)))

/-- Degree `0` of the geometric generic fibre of the shifted arithmetic specialization cone of
the Fourier transform is the degree `-1` vanishing stalk of the shifted kernel at infinity on the
finite chart. -/
def originChartStalkIso :
    Fourier ⋙ originShiftedGenericCone k ℓ ⋙ TGF ⋙ H 0 ≅ finiteFourierOriginStalkFunctor ℓ ψ :=
  isoWhiskerLeft Fourier (originShiftedConeStalkIso k ℓ) ≪≫ originFourierTraitStalkIso ℓ ψ

private theorem iso_three_hom_comm {C : Type*} [Category C] {A B C' D : C}
    (a : A ⟶ A) (b : B ⟶ B) (c : C' ⟶ C') (d : D ⟶ D)
    (e : A ≅ B) (f : B ≅ C') (g : C' ≅ D)
    (he : a ≫ e.hom = e.hom ≫ b) (hf : b ≫ f.hom = f.hom ≫ c)
    (hg : c ≫ g.hom = g.hom ≫ d) :
    a ≫ ((e ≪≫ f) ≪≫ g).hom = ((e ≪≫ f) ≪≫ g).hom ≫ d := by
  simp only [Iso.trans_hom, Category.assoc, reassoc_of% he, reassoc_of% hf, hg]

/-- The comparison carries the Galois action on the geometric generic fibre to the action on the
finite-chart vanishing stalk. -/
theorem originChartStalkIso_hom_comm (K : Dᵇc(A₀)⟦Λℓ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    (H 0).map (traitGenericFibreAction Λℓ ((originShiftedGenericCone k ℓ).obj ((Fourier).obj K)) σ) ≫
        ((originChartStalkIso ℓ ψ).app K).hom =
      ((originChartStalkIso ℓ ψ).app K).hom ≫ finiteFourierOriginStalkAction ℓ ψ S K σ := by
  let B := (originTraitRestriction k ℓ).obj ((Fourier).obj K)
  let D := (traitSpecializationGenericConeFunctor (k := k) Λℓ).obj B.obj
  have h₁ := traitGenericFibreCohomologyShiftIso_hom_comm Λℓ D (-1) 0 (-1) (by norm_num) σ
  have h₂ : (H (-1)).map (traitGenericFibreAction Λℓ D σ) ≫
      ((H (-1)).mapIso ((traitGenericConeStalkIso (k := k) ℓ).app B)).hom =
      ((H (-1)).mapIso ((traitGenericConeStalkIso (k := k) ℓ).app B)).hom ≫
        (H (-1)).map (traitVanishingStalkAction Λℓ B.obj σ) :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg (H (-1)).map (traitGenericConeStalkIso_hom_comm ℓ B σ)).trans
        (Functor.map_comp _ _ _))
  have h₃ := originFourierTraitStalkIso_hom_comm ℓ ψ K σ
  apply_unchecked iso_three_hom_comm with
    [e := (traitGenericFibreCohomologyShiftIso Λℓ (-1) 0 (-1) (by norm_num)).app D,
      f := (H (-1)).mapIso ((traitGenericConeStalkIso (k := k) ℓ).app B),
      g := (originFourierTraitStalkIso ℓ ψ).app K]
    using [h₁, h₂, h₃]

private theorem comp_hom_comm {C : Type*} [Category C] {A B Z : C} (a : A ⟶ A) (b : B ⟶ B)
    (d : Z ⟶ Z) (x : A ⟶ B) (y : B ⟶ Z) (hx : a ≫ x = x ≫ b) (hy : b ≫ y = y ≫ d) :
    a ≫ x ≫ y = (x ≫ y) ≫ d := by
  rw [← Category.assoc, hx, Category.assoc, hy, Category.assoc]

private theorem comp_square_comm {C : Type*} [Category C] {A A' B B' Z Z' : C} (m : A ⟶ A')
    (m' : B ⟶ B') (m'' : Z ⟶ Z') (x : A ⟶ B) (x' : A' ⟶ B') (y : B ⟶ Z) (y' : B' ⟶ Z')
    (hx : m ≫ x' = x ≫ m') (hy : m' ≫ y' = y ≫ m'') :
    m ≫ x' ≫ y' = (x ≫ y) ≫ m'' := by
  rw [← Category.assoc, hx, Category.assoc, hy, Category.assoc]

end Comparison

section Abstract

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Composing linear identifications `E₁`, `E₂` with the images under
`localFourierStalkScalars` of isomorphisms `I₁`, `I₂` preserves an intertwining relation: if
`E₂ w₂` is the image of `E₁ w₁` under `a`, and `a`, `b` commute with `I₁`, `I₂`, then the composite
identification carries `w₂` to the image under `b` of the composite identification of `w₁`. -/
theorem stalkScalarsTrans_comm {Γ : Type u} [Group Γ]
    {W₁ W₂ : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Γ}
    {P₁ P₂ Q₁ Q₂ : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    (E₁ : W₁ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj P₁)
    (E₂ : W₂ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj P₂)
    (I₁ : P₁ ≅ Q₁) (I₂ : P₂ ≅ Q₂) (a : P₁ ⟶ P₂) (b : Q₁ ⟶ Q₂) (w₁ : W₁) (w₂ : W₂)
    (h₁ : E₂ w₂ = ((localFourierStalkScalars ℓ).map a).hom (E₁ w₁))
    (h₂ : a ≫ I₂.hom = I₁.hom ≫ b) :
    (E₂.trans ((localFourierStalkScalars ℓ).mapIso I₂).toLinearEquiv) w₂ =
      ((localFourierStalkScalars ℓ).map b).hom
        ((E₁.trans ((localFourierStalkScalars ℓ).mapIso I₁).toLinearEquiv) w₁) := by
  have h := congrArg (fun m => ((localFourierStalkScalars ℓ).map m).hom (E₁ w₁)) h₂
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  simp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, h₁, h]

/-- A local Fourier stalk identification `E` for actions `a` on `P` stays one after composition
with the image under `localFourierStalkScalars` of an isomorphism `I : P ≅ Q` that intertwines
`a` with actions `b` on `Q`. -/
theorem IsLocalFourierStalkIdentification.trans_mapIso {Γ : Type u} [Group Γ]
    {W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Γ}
    {P Q : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    {a : Γ → (P ⟶ P)} (b : Γ → (Q ⟶ Q))
    {E : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj P}
    (hE : IsLocalFourierStalkIdentification ℓ a W E) (I : P ≅ Q)
    (hI : ∀ σ, a σ ≫ I.hom = I.hom ≫ b σ) :
    IsLocalFourierStalkIdentification ℓ b W
      (E.trans ((localFourierStalkScalars ℓ).mapIso I).toLinearEquiv) := by
  intro σ v
  apply_syntactic_congr stalkScalarsTrans_comm ℓ E E I I (a σ) (b σ) v (W.representation σ v)
    (hE σ v) (hI σ)

end Abstract

section Assembly

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) {C : Type v} [Category.{w} C]
  (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
  (e : V ⋙ originLisseInput k ℓ ≅
    K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ originShiftedGenericCone k ℓ)

set_option hygiene false in
local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
set_option hygiene false in
local notation "H" =>
  DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)))
set_option hygiene false in
local notation "TGF" => traitGenericFibreFunctor (k := k) (Profinite.padicAlgClRingObj ℓ)
set_option hygiene false in
local notation "S" => chartConeMaps (ι := endStrictRingHom k) (finiteFourierOriginChart k)
set_option hygiene false in
local notation "lfss" => localFourierStalkScalars ℓ

/-- Degree `0` of the geometric generic fibre of the complex of `V X` is the finite-chart
vanishing stalk of `K X`, through `e` and `originChartStalkIso`. -/
def originInputChartStalkIso (X : C) :
    (H 0).obj ((TGF).obj ((originLisseInput k ℓ).obj (V.obj X))) ≅
      finiteFourierOriginStalk ℓ ψ (K.obj X) :=
  (H 0).mapIso ((TGF).mapIso (e.app X)) ≪≫ (originChartStalkIso ℓ ψ).app (K.obj X)

/-- The linear identification of the monodromy of `V X` with the finite-chart vanishing stalk
of `K X`. -/
def originChartEquiv (X : C) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X) ≃ₗ[PadicAlgCl ℓ]
      (lfss).obj (finiteFourierOriginStalk ℓ ψ (K.obj X)) :=
  (originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj X)) (V.obj X) 0
      ((originLisseInputHomologyIso k ℓ).app (V.obj X))).trans
    ((lfss).mapIso (originInputChartStalkIso ℓ ψ K V e X)).toLinearEquiv

theorem originInputChartStalkIso_hom_comm (X : C) (σ : Gal(endGenericClosure k/endField k)) :
    (H 0).map (traitGenericFibreAction Λℓ ((originLisseInput k ℓ).obj (V.obj X)) σ) ≫
        (originInputChartStalkIso ℓ ψ K V e X).hom =
      (originInputChartStalkIso ℓ ψ K V e X).hom ≫
        finiteFourierOriginStalkAction ℓ ψ S (K.obj X) σ := by
  have hx := (Functor.map_comp (H 0) _ _).symm.trans
    ((congrArg (H 0).map (traitGenericFibreAction_naturality Λℓ (e.hom.app X) σ)).trans
      (Functor.map_comp (H 0) _ _))
  have hy := originChartStalkIso_hom_comm ℓ ψ (K.obj X) σ
  apply_unchecked comp_hom_comm with
    [x := (H 0).map ((TGF).map (e.hom.app X)),
      y := ((originChartStalkIso ℓ ψ).app (K.obj X)).hom]
    using [hx, hy]

/-- **Equivariance.** `originChartEquiv` carries the monodromy action on the stalk of `V X` to the
action of the finite-chart system on the vanishing stalk of `K X`. -/
theorem isLocalFourierStalkIdentification_originChartEquiv (X : C) :
    IsLocalFourierStalkIdentification ℓ (finiteFourierOriginStalkAction ℓ ψ S (K.obj X))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X))
      (originChartEquiv ℓ ψ K V e X) := by
  have hE : IsLocalFourierStalkIdentification ℓ
      (fun σ => (H 0).map (traitGenericFibreAction Λℓ ((originLisseInput k ℓ).obj (V.obj X)) σ))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X))
      (originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj X)) (V.obj X) 0
        ((originLisseInputHomologyIso k ℓ).app (V.obj X))) := by
    apply_syntactic_congr isLocalFourierStalkIdentification_originGenericMonodromyEquiv ℓ
      ((originLisseInput k ℓ).obj (V.obj X)) (V.obj X) 0
      ((originLisseInputHomologyIso k ℓ).app (V.obj X))
  exact IsLocalFourierStalkIdentification.trans_mapIso ℓ
    (finiteFourierOriginStalkAction ℓ ψ S (K.obj X)) hE (originInputChartStalkIso ℓ ψ K V e X)
    (originInputChartStalkIso_hom_comm ℓ ψ K V e X)

theorem originInputChartStalkIso_naturality {X Y : C} (g : X ⟶ Y) :
    (H 0).map ((TGF).map ((originLisseInput k ℓ).map (V.map g))) ≫
        (originInputChartStalkIso ℓ ψ K V e Y).hom =
      (originInputChartStalkIso ℓ ψ K V e X).hom ≫ finiteFourierOriginStalkMap ℓ ψ S (K.map g) := by
  have hx := ((TGF ⋙ H 0).map_comp _ _).symm.trans
    ((congrArg (TGF ⋙ H 0).map (e.hom.naturality g)).trans ((TGF ⋙ H 0).map_comp _ _))
  have hy := (originChartStalkIso ℓ ψ).hom.naturality (K.map g)
  apply_unchecked comp_square_comm with
    [x := (H 0).map ((TGF).map (e.hom.app X)),
      x' := (H 0).map ((TGF).map (e.hom.app Y)),
      y := ((originChartStalkIso ℓ ψ).app (K.obj X)).hom,
      y' := ((originChartStalkIso ℓ ψ).app (K.obj Y)).hom]
    using [hx, hy]

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The naturality of `originGenericMonodromyEquiv` for the maps induced by `V`, written with the
homology and generic fibre functors of this file. -/
theorem originGenericMonodromyEquiv_lisseInput_naturality {X Y : C} (g : X ⟶ Y)
    (x : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) :
    originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj Y)) (V.obj Y) 0
        ((originLisseInputHomologyIso k ℓ).app (V.obj Y))
        (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x) =
      ((lfss).map ((H 0).map ((TGF).map ((originLisseInput k ℓ).map (V.map g))))).hom
        (originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj X)) (V.obj X) 0
          ((originLisseInputHomologyIso k ℓ).app (V.obj X)) x) := by
  apply_syntactic_congr originGenericMonodromyEquiv_naturality ℓ
    ((originLisseInput k ℓ).map (V.map g)) (V.map g) 0
    ((originLisseInputHomologyIso k ℓ).app (V.obj X))
    ((originLisseInputHomologyIso k ℓ).app (V.obj Y))
    (originLisseInputHomologyIso_comm k ℓ (V.map g)) x

/-- **Naturality.** `originChartEquiv` carries the stalk maps of `V` to the maps induced by `K` on
the finite-chart vanishing stalks. -/
theorem originChartEquiv_naturality {X Y : C} (g : X ⟶ Y)
    (x : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) :
    originChartEquiv ℓ ψ K V e Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x) =
      ((lfss).map (finiteFourierOriginStalkMap ℓ ψ S (K.map g))).hom
        (originChartEquiv ℓ ψ K V e X x) := by
  apply_syntactic_congr stalkScalarsTrans_comm ℓ
    (originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj X)) (V.obj X) 0
      ((originLisseInputHomologyIso k ℓ).app (V.obj X)))
    (originGenericMonodromyEquiv ℓ ((originLisseInput k ℓ).obj (V.obj Y)) (V.obj Y) 0
      ((originLisseInputHomologyIso k ℓ).app (V.obj Y)))
    (originInputChartStalkIso ℓ ψ K V e X) (originInputChartStalkIso ℓ ψ K V e Y)
    ((H 0).map ((TGF).map ((originLisseInput k ℓ).map (V.map g))))
    (finiteFourierOriginStalkMap ℓ ψ S (K.map g)) x
    (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x)
    (originGenericMonodromyEquiv_lisseInput_naturality ℓ V g x)
    (originInputChartStalkIso_naturality ℓ ψ K V e g)

end Assembly

/-- **The finite-chart comparison at the origin** (Laumon (1987), (2.3.2.1) (iii)), for the
system `chartConeMaps` on the finite chart. -/
theorem fourierOriginFiniteChartComparison :
    FourierOriginFiniteChartComparisonStatement.{u, v, w} := by
  intro k _ _ ℓ _ _ ψ _
  refine ⟨chartConeMaps (ι := endStrictRingHom k) (finiteFourierOriginChart k),
    chartConeMaps_isSystem _, fun C _ K _ V e => ⟨originChartEquiv ℓ ψ K V e,
      fun X => ?_, fun X Y g x => ?_⟩⟩
  · apply_syntactic_congr isLocalFourierStalkIdentification_originChartEquiv ℓ ψ K V e X
  · apply_syntactic_congr originChartEquiv_naturality ℓ ψ K V e g x

end Langlands.Henniart.Laumon
