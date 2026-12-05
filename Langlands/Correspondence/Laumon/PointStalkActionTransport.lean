import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.FourierFiniteCycles
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AdjunctionShift

/-!
# Transport of stalk actions along isomorphisms and shifts

The action `pointStalkAction` on the stalk coefficient complex `RΓ(Spec ℤ, Rπ_* Lx^* C)` is formed
from a semilinear transport `t : L(T_τ)^* D ⟶ D` of the complex `D = Lx^* C` on the point. This
module isolates that construction (`semilinearStalkEndo`) and proves that it is natural in the
pair `(D, t)` and compatible with the shifts. It also shows that being a continuous `ℓ`-adic
representation with a finite model is invariant under isomorphisms intertwining the actions.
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

section General

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (H : D ⥤ D) (e : F ⟶ F ⋙ H)

/-- For an adjunction `F ⊣ G`, a functor `H` and a transformation `e : F ⟶ F ⋙ H`, the adjoint
of `e ≫ H(ε) ≫ t` for a map `t : H Y ⟶ Y` is natural in the pair `(Y, t)`. -/
theorem homEquiv_semilinear_naturality {Y Y' : D} (t : H.obj Y ⟶ Y) (t' : H.obj Y' ⟶ Y')
    (φ : Y ⟶ Y') (h : t ≫ φ = H.map φ ≫ t') :
    adj.homEquiv _ _ (e.app (G.obj Y) ≫ H.map (adj.counit.app Y) ≫ t) ≫ G.map φ =
      G.map φ ≫ adj.homEquiv _ _ (e.app (G.obj Y') ≫ H.map (adj.counit.app Y') ≫ t') := by
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Category.assoc, Category.assoc, h, reassoc_of% (e.naturality (G.map φ))]
  simp only [← Functor.map_comp_assoc]
  exact congrArg (fun x ↦ e.app (G.obj Y) ≫ H.map x ≫ t') (adj.counit_naturality φ).symm

/-- The image under a functor `R` of the naturality `homEquiv_semilinear_naturality`. -/
theorem map_homEquiv_semilinear_naturality (R : C ⥤ E) {Y Y' : D} (t : H.obj Y ⟶ Y)
    (t' : H.obj Y' ⟶ Y') (φ : Y ⟶ Y') (h : t ≫ φ = H.map φ ≫ t') :
    R.map (adj.homEquiv _ _ (e.app (G.obj Y) ≫ H.map (adj.counit.app Y) ≫ t)) ≫
        R.map (G.map φ) =
      R.map (G.map φ) ≫
        R.map (adj.homEquiv _ _ (e.app (G.obj Y') ≫ H.map (adj.counit.app Y') ≫ t')) := by
  rw [← R.map_comp, ← R.map_comp, homEquiv_semilinear_naturality adj H e t t' φ h]

variable [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
  [adj.CommShift ℤ] [H.CommShift ℤ] [NatTrans.CommShift e ℤ]

/-- For an adjunction `F ⊣ G` commuting with the shifts, a functor `H` and a transformation
`e : F ⟶ F ⋙ H` commuting with the shifts, the adjoint of `e ≫ H(ε) ≫ t` for a map
`t : H Y ⟶ Y` commutes with the shift: for `Y⟦n⟧` and the shifted map `t⟦n⟧` it is the
conjugate of the shift of the adjoint for `Y` and `t`. -/
theorem homEquiv_semilinear_shift (Y : D) (t : H.obj Y ⟶ Y) (n : ℤ) :
    adj.homEquiv _ _ (e.app (G.obj ((shiftFunctor D n).obj Y)) ≫
        H.map (adj.counit.app ((shiftFunctor D n).obj Y)) ≫
        (H.commShiftIso n).hom.app Y ≫ (shiftFunctor D n).map t) ≫
        (G.commShiftIso n).hom.app Y =
      (G.commShiftIso n).hom.app Y ≫ (shiftFunctor C n).map
        (adj.homEquiv _ _ (e.app (G.obj Y) ≫ H.map (adj.counit.app Y) ≫ t)) := by
  have key : e.app (G.obj ((shiftFunctor D n).obj Y)) ≫
      H.map (adj.counit.app ((shiftFunctor D n).obj Y)) ≫ (H.commShiftIso n).hom.app Y ≫
        (shiftFunctor D n).map t =
      F.map ((G.commShiftIso n).hom.app Y) ≫ (F.commShiftIso n).hom.app (G.obj Y) ≫
        (shiftFunctor D n).map (e.app (G.obj Y) ≫ H.map (adj.counit.app Y) ≫ t) := by
    have h₁ := NatTrans.shift_app_comm e n (G.obj Y)
    have h₂ := Adjunction.commShiftIso_hom_app_counit_app_shift adj (A := ℤ) n Y
    rw [Functor.commShiftIso_comp_hom_app] at h₁ h₂
    simp only [Category.assoc] at h₂
    have h₃ := (H.commShiftIso n).hom.naturality (adj.counit.app Y)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h₃
    rw [Functor.map_comp, Functor.map_comp, reassoc_of% h₁, ← reassoc_of% h₃,
      reassoc_of% (e.naturality ((G.commShiftIso n).hom.app Y))]
    simp only [← H.map_comp_assoc, h₂]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, key, (shiftFunctor C n).map_comp,
    adj.shift_unit_app]
  simp only [Category.assoc]
  rw [← Functor.commShiftIso_hom_naturality]
  simp only [Functor.map_comp, Category.assoc, Adjunction.unit_naturality_assoc]
  rfl

/-- The image under a functor `R` commuting with the shifts of `homEquiv_semilinear_shift`. -/
theorem map_homEquiv_semilinear_shift (R : C ⥤ E) [R.CommShift ℤ] (Y : D) (t : H.obj Y ⟶ Y)
    (n : ℤ) :
    R.map (adj.homEquiv _ _ (e.app (G.obj ((shiftFunctor D n).obj Y)) ≫
        H.map (adj.counit.app ((shiftFunctor D n).obj Y)) ≫
        (H.commShiftIso n).hom.app Y ≫ (shiftFunctor D n).map t)) ≫
        (R.map ((G.commShiftIso n).hom.app Y) ≫ (R.commShiftIso n).hom.app (G.obj Y)) =
      (R.map ((G.commShiftIso n).hom.app Y) ≫ (R.commShiftIso n).hom.app (G.obj Y)) ≫
        (shiftFunctor E n).map
          (R.map (adj.homEquiv _ _ (e.app (G.obj Y) ≫ H.map (adj.counit.app Y) ≫ t))) := by
  rw [← R.map_comp_assoc, homEquiv_semilinear_shift adj H e Y t n, R.map_comp_assoc,
    Category.assoc, Functor.commShiftIso_hom_naturality]

end General

section Stalk

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F] (τ : F →+* F)

/-- The endomorphism of the stalk coefficient complex `RΓ(Spec ℤ, Rπ_* D)` of a complex `D` on a
point `Spec F` induced by a semilinear transport `t : L(T_τ)^* D ⟶ D`: the derived sections of
the adjoint, under `Lπ^* ⊣ Rπ_*`, of `Lπ^* Rπ_* D ≅ L(T_τ)^* Lπ^* Rπ_* D ⟶ L(T_τ)^* D ⟶ D`. -/
def semilinearStalkEndo
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (t : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj D ⟶ D) :
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D) ⟶
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app D) ≫ t))

/-- `pointStalkAction` is `semilinearStalkEndo` of the semilinear transport. -/
theorem pointStalkAction_eq_semilinearStalkEndo {k : Type u} [Field k] {A : Type u} [CommRing A]
    {ι₀ : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι₀ f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι₀ f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      semilinearStalkEndo Λ τ (L((x)^*⟦Λ⟧).obj C)
        (pointStalkSemilinearTransport Λ C act x σ hσ τ hx) :=
  rfl

/-- **Naturality of the stalk endomorphism.** A map `φ : D ⟶ D'` intertwining the semilinear
transports intertwines the induced endomorphisms of the stalk coefficient complexes. -/
theorem semilinearStalkEndo_naturality
    {D D' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    (t : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj D ⟶ D)
    (t' : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj D' ⟶ D') (φ : D ⟶ D')
    (h : t ≫ φ = L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map φ ≫ t') :
    semilinearStalkEndo Λ τ D t ≫ pointComplexMap Λ φ =
      pointComplexMap Λ φ ≫ semilinearStalkEndo Λ τ D' t' :=
  map_homEquiv_semilinear_naturality (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor t t' φ h

/-- The stalk coefficient complex commutes with the shifts. -/
def pointSectionsShiftIso
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))) (n : ℤ) :
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj ((shiftFunctor _ n).obj D)) ≅
      (shiftFunctor _ n).obj ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D)) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      ((R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).commShiftIso n).app D) ≪≫
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.commShiftIso n).app _

/-- **The stalk endomorphism commutes with the shifts.** For the shifted transport
`L(T_τ)^*(D⟦n⟧) ≅ (L(T_τ)^* D)⟦n⟧ ⟶ D⟦n⟧` the stalk endomorphism of `D⟦n⟧` is the shift of
that of `D`, through `pointSectionsShiftIso`. -/
theorem semilinearStalkEndo_shift
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (t : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj D ⟶ D) (n : ℤ) :
    semilinearStalkEndo Λ τ ((shiftFunctor _ n).obj D)
        ((L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).commShiftIso n).hom.app D ≫
          (shiftFunctor _ n).map t) ≫ (pointSectionsShiftIso Λ D n).hom =
      (pointSectionsShiftIso Λ D n).hom ≫ (shiftFunctor _ n).map (semilinearStalkEndo Λ τ D t) :=
  map_homEquiv_semilinear_shift (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor D t n

end Stalk

/-- **Continuity with a finite model is invariant under isomorphism.** An isomorphism of
`Γ ℚ̄_ℓ`-modules intertwining two families of endomorphisms carries a continuous finite-model
structure on one to the other. -/
theorem IsContinuousFiniteModelStalk.of_iso (ℓ : ℕ) [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G]
    {M M' : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    {ρ : G → (M ⟶ M)} {ρ' : G → (M' ⟶ M')} (e : M ≅ M')
    (h : ∀ g, ρ g ≫ e.hom = e.hom ≫ ρ' g) (hM : IsContinuousFiniteModelStalk ℓ M ρ) :
    IsContinuousFiniteModelStalk ℓ M' ρ' := by
  obtain ⟨V, h₁, h₂, e₀, hs, hρ⟩ := hM
  refine ⟨V, h₁, h₂, e₀.trans e.toLinearEquiv.toAddEquiv, fun c v ↦ ?_, fun g v ↦ ?_⟩
  · change e.hom (e₀ (c • v)) = _ • e.hom (e₀ v)
    rw [hs, map_smul]
  · change e.hom (e₀ _) = (ρ' g).hom (e.hom (e₀ v))
    rw [hρ, ← ModuleCat.comp_apply, h, ModuleCat.comp_apply]

end Langlands.Henniart.Laumon
