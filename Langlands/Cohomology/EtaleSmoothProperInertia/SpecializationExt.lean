import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.SmoothProperSpecialization
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections
import Langlands.CategoryTheory.DerivedPlusGeneratorDetection

/-!
# The specialization isomorphism of weil-conjectures on `Ext` groups
-/

noncomputable section

universe w₁ w₂ u

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open Langlands.CategoryTheory.DerivedPlusGeneratorDetection

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- Over a strictly henselian local ring `R`, a morphism `φ` of `D⁺((Spec R)_ét, Λ)` whose pullback
to the closed geometric point is invertible induces a bijection on morphisms out of `Λ[0]`, the
free sheaf on the terminal object placed in degree `0`. -/
theorem bijective_comp_of_isIso_closedGeometricPoint (R : Type u) [CommRing R]
    [IsStrictlyHenselianLocalRing R]
    {L L' : DerivedCategory.Plus (Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : L ⟶ L')
    (hφ : IsIso (D+((Scheme.closedGeometricPoint R)^*[ModuleCat.{u + 1} Λ]).map φ)) :
    Function.Bijective (fun β : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.freeSheaf Λ _).obj (⊤_ (Spec (.of R)).Etale)) ⟶ L => β ≫ φ) := by
  let s₀ := (Scheme.closedGeometricPoint R)^*[ModuleCat.{u + 1} Λ]
  have h₀ : IsIso (s₀.map ((DerivedCategory.Plus.homologyFunctor _ 0).map φ)) := by
    have : IsIso ((D+(s₀) ⋙ DerivedCategory.Plus.homologyFunctor _ 0).map φ) := by
      dsimp
      infer_instance
    exact (NatIso.isIso_map_iff (s₀.mapDerivedCategoryPlusHomologyFunctorIso 0) φ).2 this
  have h₁ := Etale.isIso_app_terminal_of_isIso_upperStar_residue_map R
    ((DerivedCategory.Plus.homologyFunctor _ 0).map φ)
  have hc : (Etale.derivedHomToSections (⊤_ (Spec (.of R)).Etale) L') ∘
        (fun β : (DerivedCategory.Plus.singleFunctor _ 0).obj
          ((Etale.freeSheaf Λ _).obj (⊤_ (Spec (.of R)).Etale)) ⟶ L => β ≫ φ) =
      (((DerivedCategory.Plus.homologyFunctor _ 0).map φ).hom.app (op (⊤_ (Spec (.of R)).Etale))) ∘
        (Etale.derivedHomToSections (⊤_ (Spec (.of R)).Etale) L) := by
    funext β
    exact Etale.derivedHomToSections_comp _ φ β
  rw [← Function.Bijective.of_comp_iff' (Etale.bijective_derivedHomToSections_terminal R L'), hc]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h₁).comp
    (Etale.bijective_derivedHomToSections_terminal R L)

/-- The form of `bijective_comp_of_isIso_closedGeometricPoint` for every shift of `Λ[0]`. -/
theorem bijective_comp_shift_of_isIso_closedGeometricPoint (R : Type u) [CommRing R]
    [IsStrictlyHenselianLocalRing R]
    {L L' : DerivedCategory.Plus (Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : L ⟶ L')
    (hφ : IsIso (D+((Scheme.closedGeometricPoint R)^*[ModuleCat.{u + 1} Λ]).map φ)) (k : ℤ) :
    Function.Bijective (fun β : ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.freeSheaf Λ _).obj (⊤_ (Spec (.of R)).Etale)))⟦k⟧ ⟶ L => β ≫ φ) := by
  let G := D+((Scheme.closedGeometricPoint R)^*[ModuleCat.{u + 1} Λ])
  have : IsIso ((G ⋙ shiftFunctor _ (-k)).map φ) := by
    dsimp
    infer_instance
  have hG : IsIso (G.map (φ⟦-k⟧')) := (NatIso.isIso_map_iff (G.commShiftIso (-k)) φ).2 this
  have h := (Langlands.CategoryTheory.bijective_comp_shift_iff _ φ (-k)).1
    (bijective_comp_of_isIso_closedGeometricPoint R _ hG)
  rwa [neg_neg] at h

/-- **The specialization isomorphism on `Ext` groups.** Let `R` be a strictly henselian local
ring, `π : X ⟶ Spec R` smooth and proper, `t : Spec Ω ⟶ Spec R` a geometric point with base
change `h : X_t ⟶ X`, `Λ` a coefficient ring killed by an integer `N ≠ 0` invertible in `R`, and
`F` a locally constant sheaf of `Λ`-modules on `X_ét`. Then for every `m` the inverse image along
`h` is bijective on `Ext^m(Λ[X], F)`, where `Λ[X]` is the free sheaf on the terminal object. -/
theorem bijective_mapExactFunctor_upperStar_of_smooth_of_isProper
    (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of R)} {X Xt : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) [Smooth π] [IsProper π] {πt : Xt ⟶ Spec (.of Ω)} {h : Xt ⟶ X}
    (sq : IsPullback πt h t π) (N : ℕ) (hN₀ : N ≠ 0) (hN : (N : Λ) = 0)
    (hNR : IsUnit (N : Γ(Spec (.of R), ⊤)))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [Scheme.IsLocallyConstantSheaf F]
    [HasExt.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
    [HasExt.{w₂} (Sheaf Xt.smallEtaleTopology (ModuleCat.{u + 1} Λ))] (m : ℕ) :
    Function.Bijective (fun e : Abelian.Ext ((Etale.freeSheaf Λ X).obj (⊤_ X.Etale)) F m =>
      e.mapExactFunctor ((h)^*[ModuleCat.{u + 1} Λ])) := by
  rw [bijective_mapExactFunctor_iff_plus]
  rw [← bijective_comp_unit_iff
    (Etale.derivedUpperStarLowerStarAdjunctionPlus (ModuleCat.{u + 1} Λ) h)]
  have hS := Etale.isIso_upperStar_map_lowerStar_map_unit_of_smooth_of_isProper Λ π sq N hN₀ hN
    hNR (IsPullback.of_hasPullback π (Scheme.closedGeometricPoint R)) F
  have hB := bijective_comp_shift_of_isIso_closedGeometricPoint R _ hS (-(m : ℤ))
  rw [← Langlands.CategoryTheory.bijective_comp_iff_of_adjunction
    (Etale.derivedUpperStarLowerStarAdjunctionPlus (ModuleCat.{u + 1} Λ) π)] at hB
  let e := (shiftFunctor _ (-(m : ℤ))).mapIso (Etale.singleFreeSheafTerminalUpperStarIso π) ≪≫
    ((D+((π)^*[ModuleCat.{u + 1} Λ]).commShiftIso (-(m : ℤ))).app _).symm
  convert (e.homCongr (Iso.refl _)).symm.bijective.comp
    (hB.comp (e.homCongr (Iso.refl _)).bijective) using 1
  funext x
  simp [Iso.homCongr]

end Langlands.Cohomology.EtaleSmoothProperInertia
