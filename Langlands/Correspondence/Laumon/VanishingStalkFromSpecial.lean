import Langlands.Correspondence.Laumon.VanishingStalkActionComparison

/-!
# Vanishing stalks when the nearby stalk vanishes

If the nearby stalk at a point vanishes, the connecting morphism of the
specialization triangle identifies the vanishing stalk with the shifted
special stalk. The third square of a semilinear morphism of triangles
gives equivariance.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))

local notation "ι₀" => endStrictRingHom k
local notation "T" => chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)

/-- The shift of a semilinear map `a : U X ⟶ X` along an endofunctor `U` commuting with
the shift: `U (X[1]) ≅ (U X)[1] ⟶ X[1]`. -/
def shiftedSemilinear {C : Type*} [Category* C] [HasShift C ℤ] (U : C ⥤ C) [U.CommShift ℤ]
    (Y : C) (a : U.obj Y ⟶ Y) : U.obj ((shiftFunctor C (1 : ℤ)).obj Y) ⟶
      (shiftFunctor C (1 : ℤ)).obj Y :=
  (U.commShiftIso (1 : ℤ)).hom.app Y ≫ (shiftFunctor C (1 : ℤ)).map a

/-- The third map of the image of a triangle under an endofunctor, followed by the shift
of a semilinear map, is the image of the third map followed by the shifted semilinear
map. -/
theorem mapTriangle_mor₃_comp_shift_map {C : Type*} [Category* C] [HasShift C ℤ]
    (U : C ⥤ C) [U.CommShift ℤ] (Δ : Triangle C) (a : U.obj Δ.obj₁ ⟶ Δ.obj₁) :
    (U.mapTriangle.obj Δ).mor₃ ≫ (shiftFunctor C (1 : ℤ)).map a =
      U.map Δ.mor₃ ≫ shiftedSemilinear U Δ.obj₁ a :=
  Category.assoc _ _ _

/-- The special-fibre action, typed at the first vertex of the chosen specialization
triangle. -/
def specialTriangleAction (f : X ⟶ Spec (.of (endRing k)))
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)).obj₁ ⟶
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)).obj₁ :=
  specialFibreAction Λ f B σ hσ

/-- The shifted semilinear action on the shifted special restriction, obtained from the
shift compatibility of semilinear pullback. -/
def shiftedSpecialTriangleAction (f : X ⟶ Spec (.of (endRing k)))
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        ((chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)).obj₁⟦(1 : ℤ)⟧) ⟶
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)).obj₁⟦(1 : ℤ)⟧ :=
  shiftedSemilinear L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
    (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)).obj₁
    (specialTriangleAction Λ f B σ hσ)

variable {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)

/-- At a point where the nearby stalk vanishes, the connecting morphism of the
specialization triangle has invertible stalk. -/
theorem isIso_pointMap_vanishingTriangle_mor₃
    (hΨ : IsZero (L((y)^*⟦Λ⟧).obj (T).obj₂)) :
    IsIso (L((y)^*⟦Λ⟧).map (T).mor₃) := by
  have h := (L((y)^*⟦Λ⟧)).map_distinguished T (chosenCoconeTriangle_distinguished _)
  have h₃ : IsIso (L((y)^*⟦Λ⟧).map (T).mor₃ ≫
      ((L((y)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).hom.app (T).obj₁) :=
    (Triangle.isZero₂_iff_isIso₃ _ h).1 hΨ
  exact IsIso.of_isIso_comp_right _ (((L((y)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).hom.app (T).obj₁)

/-- The connecting morphism gives an isomorphism of stalk cohomology at a point where
the nearby stalk vanishes. -/
def vanishingToShiftedSpecialStalkIso (hΨ : IsZero (L((y)^*⟦Λ⟧).obj (T).obj₂)) (n : ℤ) :
    pointStalkCohomology Λ f (T).obj₃ y n ≅ pointStalkCohomology Λ f ((T).obj₁⟦(1 : ℤ)⟧) y n :=
  pointStalkCohomologyIsoOfIsIso Λ y (T).mor₃ (isIso_pointMap_vanishingTriangle_mor₃ Λ B y hΨ) n

variable
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B)

/-- For an action compatible with the specialization triangle, the third map of the
pulled-back triangle intertwines it with the shifted special action. -/
theorem vanishingToShiftedSpecial_mapTriangle
    (hAct : IsVanishingCyclesAction (ι := ι₀) Λ f B act)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀) :
    act σ hσ ≫ (T).mor₃ =
      ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj T).mor₃ ≫
        (shiftFunctor _ (1 : ℤ)).map (specialTriangleAction Λ f B σ hσ) := by
  let U := L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
  let Δ := T
  have hTri : ∃ θ : U.mapTriangle.obj Δ ⟶ Δ,
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = nearbyCyclesAction Λ f B σ hσ ∧ θ.hom₃ = act σ hσ :=
    hAct.1 σ hσ
  obtain ⟨θ, h₁, _, h₃⟩ := hTri
  have h₁' : θ.hom₁ = specialTriangleAction Λ f B σ hσ := h₁
  have w : (U.mapTriangle.obj Δ).mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map θ.hom₁ =
      θ.hom₃ ≫ Δ.mor₃ := θ.comm₃
  exact (congrArg (· ≫ Δ.mor₃) h₃.symm).trans (w.symm.trans
    (congrArg (fun φ => (U.mapTriangle.obj Δ).mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map φ) h₁'))

/-- For an action compatible with the specialization triangle, the connecting morphism
intertwines it with the shifted special action. -/
theorem vanishingToShiftedSpecial_semilinear
    (hAct : IsVanishingCyclesAction (ι := ι₀) Λ f B act)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀) :
    act σ hσ ≫ (T).mor₃ =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (T).mor₃ ≫
        shiftedSpecialTriangleAction Λ f B σ hσ :=
  (vanishingToShiftedSpecial_mapTriangle Λ B act hAct σ hσ).trans
    (mapTriangle_mor₃_comp_shift_map (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)) T
      (specialTriangleAction Λ f B σ hσ))

/-- The connecting isomorphism at a point with vanishing nearby stalk intertwines a
compatible vanishing action and the shifted special action. -/
theorem vanishingToShiftedSpecialStalkIso_equivariant
    (hΨ : IsZero (L((y)^*⟦Λ⟧).obj (T).obj₂)) (n : ℤ)
    (hAct : IsVanishingCyclesAction (ι := ι₀) Λ f B act)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (τ : F →+* F)
    (hy : y ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ y) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f (T).obj₃ act y σ hσ τ hy) ≫
          (vanishingToShiftedSpecialStalkIso Λ B y hΨ n).hom =
      (vanishingToShiftedSpecialStalkIso Λ B y hΨ n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (pointStalkAction Λ f ((T).obj₁⟦(1 : ℤ)⟧) (shiftedSpecialTriangleAction Λ f B) y σ hσ
            τ hy) :=
  pointStalkCohomologyIsoOfIsIso_equivariant Λ y act (shiftedSpecialTriangleAction Λ f B) (T).mor₃
    (isIso_pointMap_vanishingTriangle_mor₃ Λ B y hΨ) n σ hσ τ hy
    (vanishingToShiftedSpecial_semilinear Λ B act hAct σ hσ)

end Langlands.Henniart.Laumon
