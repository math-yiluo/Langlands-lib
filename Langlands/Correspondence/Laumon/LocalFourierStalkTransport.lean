import Langlands.Correspondence.Laumon.PointStalkActionTransport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BaseChangePaste
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocalizingBaseChange
import Langlands.Correspondence.Laumon.PointStalkActionTransfer

/-!
# Semilinear transports along chart comparisons and shifts

The stalk actions `pointStalkAction` are formed from semilinear transports
`L(T_τ)^* Lx^* C ⟶ Lx^* C` (`pointStalkSemilinearTransport`). This module shows that these
transports are compatible with an equivariant comparison `L(g)^* C₂ ⟶ C₁` along a map of special
fibres, and with the shift of a complex and of its action maps.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon


section GeneralShift

variable {D₀ D₁ : Type*} [Category D₀] [Category D₁] [HasShift D₀ ℤ] [HasShift D₁ ℤ]
  (Fx : D₁ ⥤ D₀) (Fs : D₁ ⥤ D₁) (FT : D₀ ⥤ D₀) [Fx.CommShift ℤ] [Fs.CommShift ℤ]
  [FT.CommShift ℤ]

/-- A transport `α₀ ≫ Fx(a)` commutes with the shifts when its comparison `α₀` does: for the
shifted map `a⟦n⟧` and the comparison `α₁` at `C⟦n⟧` it is the conjugate of the shift of the
transport for `a`. -/
theorem transport_shift (C : D₁) (a : Fs.obj C ⟶ C) (n : ℤ)
    (α₀ : (Fx ⋙ FT).obj C ⟶ (Fs ⋙ Fx).obj C)
    (α₁ : (Fx ⋙ FT).obj ((shiftFunctor D₁ n).obj C) ⟶ (Fs ⋙ Fx).obj ((shiftFunctor D₁ n).obj C))
    (hα : ((Fx ⋙ FT).commShiftIso n).hom.app C ≫ (shiftFunctor D₀ n).map α₀ =
      α₁ ≫ ((Fs ⋙ Fx).commShiftIso n).hom.app C) :
    (α₁ ≫ Fx.map ((Fs.commShiftIso n).hom.app C ≫ (shiftFunctor D₁ n).map a)) ≫
        (Fx.commShiftIso n).hom.app C =
      FT.map ((Fx.commShiftIso n).hom.app C) ≫ (FT.commShiftIso n).hom.app (Fx.obj C) ≫
        (shiftFunctor D₀ n).map (α₀ ≫ Fx.map a) := by
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hα
  simp only [Functor.comp_obj, Category.assoc] at hα
  rw [Functor.map_comp, Category.assoc, Category.assoc, Functor.commShiftIso_hom_naturality,
    ← reassoc_of% hα, (shiftFunctor D₀ n).map_comp]

end GeneralShift

section GeneralComparison

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]

/-- The diagram chase behind `pointStalkSemilinearTransport_comparison`, in abstract categories:
transports `θ ≫ Lx(a)` built from comparisons of pasted squares are intertwined by the
comparison `Lx₂ K₂ ≅ Lx₁ Lg K₂ ⟶ Lx₁ K₁` of an equivariant map `Θ : Lg K₂ ⟶ K₁`. -/
theorem transport_comparison_aux {Lx₁ : C₁ ⥤ D} {Lg : C₂ ⥤ C₁} {LT : D ⥤ D} {Ls₁ : C₁ ⥤ C₁}
    {Ls₂ : C₂ ⥤ C₂} {Lx₂ : C₂ ⥤ D} (θ₁ : Lx₁ ⋙ LT ≅ Ls₁ ⋙ Lx₁) (θg : Lg ⋙ Ls₁ ≅ Ls₂ ⋙ Lg)
    (θ₂ : Lx₂ ⋙ LT ≅ Ls₂ ⋙ Lx₂) (c : Lx₂ ≅ Lg ⋙ Lx₁) (K₂ : C₂) (K₁ : C₁)
    (hp : LT.map (c.hom.app K₂) ≫ θ₁.hom.app (Lg.obj K₂) ≫ Lx₁.map (θg.hom.app K₂) =
      θ₂.hom.app K₂ ≫ c.hom.app (Ls₂.obj K₂))
    (a₁ : Ls₁.obj K₁ ⟶ K₁) (a₂ : Ls₂.obj K₂ ⟶ K₂) (Θ : Lg.obj K₂ ⟶ K₁)
    (hΘ : Ls₁.map Θ ≫ a₁ = θg.hom.app K₂ ≫ Lg.map a₂ ≫ Θ)
    (St₁ St₂ : D) (h₁ : Lx₁.obj K₁ = St₁) (h₂ : Lx₂.obj K₂ = St₂)
    (T₁ : LT.obj St₁ ⟶ St₁) (T₂ : LT.obj St₂ ⟶ St₂)
    (hT₁ : HEq T₁ (θ₁.hom.app K₁ ≫ Lx₁.map a₁)) (hT₂ : HEq T₂ (θ₂.hom.app K₂ ≫ Lx₂.map a₂))
    (m : St₂ ⟶ St₁) (hm : HEq m (c.hom.app K₂ ≫ Lx₁.map Θ)) :
    T₂ ≫ m = LT.map m ≫ T₁ := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hT₁
  obtain rfl := eq_of_heq hT₂
  obtain rfl := eq_of_heq hm
  have n₁ := c.hom.naturality a₂
  have n₂ := θ₁.hom.naturality Θ
  dsimp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂
  have h' := congrArg Lx₁.map hΘ
  simp only [Functor.map_comp] at h'
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₁, ← reassoc_of% hp, ← h', reassoc_of% n₂]

end GeneralComparison

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι₀ : A →+* endStrictRing k}

/-- Shift compatibility of the transport along an equality of morphisms. -/
theorem eqToHom_leftDerivedUpperStar_shift {Y Z : Scheme.{u}} {a a' : Y ⟶ Z} (h : a = a')
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) (n : ℤ) :
    eqToHom (congrArg (fun y ↦ (L((y)^*⟦Λ⟧)).obj ((shiftFunctor _ n).obj C)) h) ≫
        (L((a')^*⟦Λ⟧).commShiftIso n).hom.app C =
      (L((a)^*⟦Λ⟧).commShiftIso n).hom.app C ≫
        (shiftFunctor _ n).map (eqToHom (congrArg (fun y ↦ (L((y)^*⟦Λ⟧)).obj C) h)) := by
  subst h
  simp

/-- **The pullback comparison of a square commutes with the shifts.** It is proved from the shift
compatibility of the composition isomorphisms. -/
theorem pullbackSquareComparison_hom_app_shift {X₀ X₁ Y₀ Y₁ : Scheme.{u}} {g' : X₀ ⟶ X₁}
    {p' : X₀ ⟶ Y₀} {p : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁} (sq : CommSq g' p' p g)
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y₁) Ab.{u + 1})
      (condensedRingObj Λ Y₁))) (n : ℤ) :
    ((L((g)^*⟦Λ⟧) ⋙ L((p')^*⟦Λ⟧)).commShiftIso n).hom.app C ≫
        (shiftFunctor _ n).map ((pullbackSquareComparison Λ sq).hom.app C) =
      (pullbackSquareComparison Λ sq).hom.app ((shiftFunctor _ n).obj C) ≫
        ((L((p)^*⟦Λ⟧) ⋙ L((g')^*⟦Λ⟧)).commShiftIso n).hom.app C := by
  have hA := NatTrans.shift_app_comm (leftDerivedUpperStarComp Λ p' g).inv n C
  have hB := eqToHom_leftDerivedUpperStar_shift Λ sq.w.symm C n
  have hC := NatTrans.shift_app_comm (leftDerivedUpperStarComp Λ g' p).hom n C
  simp only [pullbackSquareComparison_hom_app, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hA, ← reassoc_of% hB, hC]

/-- **The semilinear transport commutes with the shifts.** -/
theorem pointStalkSemilinearTransport_shiftedActionMaps {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (n : ℤ)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι₀ f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkSemilinearTransport Λ ((shiftFunctor _ n).obj C) (shiftedActionMaps Λ C act n)
        x σ hσ τ hx ≫ (L((x)^*⟦Λ⟧).commShiftIso n).hom.app C =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map ((L((x)^*⟦Λ⟧).commShiftIso n).hom.app C) ≫
        (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).commShiftIso n).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        (shiftFunctor _ n).map (pointStalkSemilinearTransport Λ C act x σ hσ τ hx) := by
  have e₁ : pointStalkSemilinearTransport Λ ((shiftFunctor _ n).obj C)
      (shiftedActionMaps Λ C act n) x σ hσ τ hx =
      (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app ((shiftFunctor _ n).obj C) ≫
        L((x)^*⟦Λ⟧).map (shiftedActionMaps Λ C act n σ hσ) := by
    rw [pullbackSquareComparison_hom_app]
    unfold pointStalkSemilinearTransport
    simp only [Category.assoc]
  have e₂ : pointStalkSemilinearTransport Λ C act x σ hσ τ hx =
      (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map (act σ hσ) := by
    rw [pullbackSquareComparison_hom_app]
    unfold pointStalkSemilinearTransport
    simp only [Category.assoc]
  have key : ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app ((shiftFunctor _ n).obj C) ≫
        L((x)^*⟦Λ⟧).map (shiftedActionMaps Λ C act n σ hσ)) ≫
        (L((x)^*⟦Λ⟧).commShiftIso n).hom.app C =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map ((L((x)^*⟦Λ⟧).commShiftIso n).hom.app C) ≫
        (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).commShiftIso n).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        (shiftFunctor _ n).map ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫
          L((x)^*⟦Λ⟧).map (act σ hσ)) := by
    exact transport_shift L((x)^*⟦Λ⟧) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧) C (act σ hσ) n
      ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C)
      ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app ((shiftFunctor _ n).obj C))
      (pullbackSquareComparison_hom_app_shift Λ (CommSq.mk hx) C n)
  exact (congrArg (· ≫ (L((x)^*⟦Λ⟧).commShiftIso n).hom.app C) e₁).trans
    (key.trans (congrArg (fun z ↦ L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
      ((L((x)^*⟦Λ⟧).commShiftIso n).hom.app C) ≫
      (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).commShiftIso n).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
      (shiftFunctor _ n).map z) e₂.symm))

/-- **The semilinear transports along an equivariant comparison.** Let `g` be a map of special
fibres commuting with `s_σ`, and `Θ : L(g)^* C₂ ⟶ C₁` intertwine the action maps. At a point `x₁`
of the first special fibre and its image `x₂ = x₁ ≫ g`, the induced map of stalks
`Lx₂^* C₂ ≅ Lx₁^* Lg^* C₂ ⟶ Lx₁^* C₁` intertwines the semilinear transports. -/
theorem pointStalkSemilinearTransport_comparison {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
    (g : strictChartSpecial ι₀ f₁ ⟶ strictChartSpecial ι₀ f₂)
    (C₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₁)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f₁))))
    (C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₂)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f₂))))
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
    (act₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C₂ ⟶ C₂)
    (Θ : L((g)^*⟦Λ⟧).obj C₂ ⟶ C₁)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (sq : CommSq g (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) g)
    (hΘ : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map Θ ≫ act₁ σ hσ =
      (pullbackSquareComparison Λ sq).hom.app C₂ ≫ L((g)^*⟦Λ⟧).map (act₂ σ hσ) ≫ Θ)
    {F : Type u} [CommRing F] (x₁ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₁)
    (x₂ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₂) (hx : x₁ ≫ g = x₂) (τ : F →+* F)
    (hx₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (hx₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂) :
    pointStalkSemilinearTransport Λ C₂ act₂ x₂ σ hσ τ hx₂ ≫
        ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map Θ) =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map Θ) ≫
        pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ hσ τ hx₁ := by
  subst hx
  exact transport_comparison_aux (pullbackSquareComparison Λ (CommSq.mk hx₁))
    (pullbackSquareComparison Λ sq) (pullbackSquareComparison Λ (CommSq.mk hx₂))
    (leftDerivedUpperStarComp Λ x₁ g) C₂ C₁
    (pullbackSquareComparison_paste Λ _ _ _ _) (act₁ σ hσ) (act₂ σ hσ) Θ hΘ
    (L((x₁)^*⟦Λ⟧).obj C₁) (L((x₁ ≫ g)^*⟦Λ⟧).obj C₂) rfl rfl
    (pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ hσ τ hx₁)
    (pointStalkSemilinearTransport Λ C₂ act₂ (x₁ ≫ g) σ hσ τ hx₂)
    (heq_of_eq (pointStalkSemilinearTransport_eq Λ C₁ act₁ x₁ σ hσ τ hx₁))
    (heq_of_eq (pointStalkSemilinearTransport_eq Λ C₂ act₂ (x₁ ≫ g) σ hσ τ hx₂))
    _ HEq.rfl

/-- `pointStalkSemilinearTransport_comparison` for a comparison `Θ : L(g)^* C₂ ⟶ C₁⟦n⟧` with a
shifted complex, whose equivariance is stated with the shift compatibility of `L(s_σ)^*`
unfolded. -/
theorem pointStalkSemilinearTransport_comparison_shift {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
    (g : strictChartSpecial ι₀ f₁ ⟶ strictChartSpecial ι₀ f₂)
    (C₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₁)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f₁))))
    (C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f₂)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f₂))))
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
    (act₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C₂ ⟶ C₂) (n : ℤ)
    (Θ : L((g)^*⟦Λ⟧).obj C₂ ⟶ (shiftFunctor _ n).obj C₁)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (sq : CommSq g (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) g)
    (hΘ : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map Θ ≫
        (L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app C₁ ≫
          (shiftFunctor _ n).map (act₁ σ hσ) =
      (pullbackSquareComparison Λ sq).hom.app C₂ ≫ L((g)^*⟦Λ⟧).map (act₂ σ hσ) ≫ Θ)
    {F : Type u} [CommRing F] (x₁ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₁)
    (x₂ : Spec (.of F) ⟶ strictChartSpecial ι₀ f₂) (hx : x₁ ≫ g = x₂) (τ : F →+* F)
    (hx₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (hx₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂) :
    pointStalkSemilinearTransport Λ C₂ act₂ x₂ σ hσ τ hx₂ ≫
        ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map Θ) =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map Θ) ≫
        pointStalkSemilinearTransport Λ ((shiftFunctor _ n).obj C₁)
          (shiftedActionMaps Λ C₁ act₁ n) x₁ σ hσ τ hx₁ :=
  pointStalkSemilinearTransport_comparison Λ g ((shiftFunctor _ n).obj C₁) C₂
    (shiftedActionMaps Λ C₁ act₁ n) act₂ Θ σ hσ sq hΘ x₁ x₂ hx τ hx₁ hx₂

end Langlands.Henniart.Laumon
