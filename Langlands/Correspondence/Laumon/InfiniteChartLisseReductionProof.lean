import Langlands.Correspondence.Laumon.InfiniteChartLisseReduction
import Langlands.Correspondence.Laumon.InfiniteKernelFactorization
import Langlands.Correspondence.Laumon.ChartSpecializationTwist
import Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable

/-!
# Vanishing over the lisse locus at infinity from the constant coefficient case

This file proves `Langlands.Henniart.Laumon.InfiniteFourierLisseVanishingReductionStatement`:
if the vanishing cycles of the kernel at infinity vanish on `A × s̄_∞'` for the constant
coefficient `ℚ̄_ℓ`, then for every bounded constructible complex `K` on `A` they vanish on
`U × s̄_∞'` for every open `U ⊆ A` on which the cohomology sheaves of `K` are lisse. This is a
bounded-complex version of Laumon 1987, (2.3.3.1)(i), printed p. 161, whose input is a perverse
sheaf with lisse restriction to `U` placed in degree `−1` ((2.3.1), printed p. 157). Laumon's
proof invokes his theorem (1.3.1.2), printed p. 146; the proof here twists the constant
coefficient case by `K` instead.

Over the open `O = q⁻¹(U)` of the chart at `∞'`, with `q` the projection to the source line `D`,
the kernel `B_K` is the shifted tensor product of the kernel `B_ℚ̄ℓ` of the constant
coefficient with the pullback of `K|_U`, which is dualizable because the cohomology sheaves of
`K|_U` are lisse. The vanishing cycles vanish on the special fibre of the strict chart of `O`
exactly when the specialization map of the restricted kernel is an isomorphism, and the
specialization map stays an isomorphism under shifts and under tensoring with a dualizable
complex.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Opens

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X Y Z : Scheme.{u}} (f : X ⟶ Spec (.of A)) (s : X ⟶ Y) (t : Y ⟶ Z)

/-- The open of the special fibre of the strict chart of `X` lying over an open `W ⊆ Z`, for a
morphism `s ≫ t : X ⟶ Z`, is the image of the special fibre of the strict chart of the open
`(s ≫ t)⁻¹(W) ⊆ X`. -/
theorem preimage_eq_opensRange_strictChartSpecialMap (W : Z.Opens) :
    (((traitNearbyModel ι f).i ≫ (strictChartProjection ι f ≫ s)) ≫ t) ⁻¹ᵁ W =
      (strictChartSpecialMap ι ((s ≫ t) ⁻¹ᵁ W).ι rfl).opensRange := by
  have e₁ := @opensRange_eq_preimage_of_isPullback _ _ _ _ _ _ _ _
    (isOpenImmersion_strictChartMap ι (f₂ := f) ((s ≫ t) ⁻¹ᵁ W).ι rfl)
    (isOpenImmersion_strictChartSpecialMap ι (f₂ := f) ((s ≫ t) ⁻¹ᵁ W).ι rfl)
    (isPullback_strictChartSpecialMap ι (f₂ := f) ((s ≫ t) ⁻¹ᵁ W).ι rfl).flip
  have e₂ := opensRange_eq_preimage_of_isPullback
    (isPullback_strictChartMap ι (f₂ := f) ((s ≫ t) ⁻¹ᵁ W).ι rfl)
  rw [Scheme.Opens.opensRange_ι] at e₂
  rw [e₁]
  exact (congrArg (fun V ↦ (traitNearbyModel ι f).i ⁻¹ᵁ V) e₂).symm

/-- For an open immersion `a : P ⟶ Z` and an open `U ⊆ P`, the image of `U` in `Z` lies in the
image of `P`, written as the image of the open `⊤ ⊆ P`. -/
theorem opensRange_ι_comp_le_top {P : Scheme.{u}} (a : P ⟶ Z) [IsOpenImmersion a]
    (U : P.Opens) : (U.ι ≫ a).opensRange ≤ ((⊤ : P.Opens).ι ≫ a).opensRange := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Opens.opensRange_ι]
  exact Scheme.Hom.image_mono _ le_top

end Opens

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Restriction

/-- If the derived pullback of `K` to an open `V'` is zero, then so is its derived pullback to
every smaller open `V ≤ V'`. -/
theorem isZero_leftDerivedUpperStar_ι_of_le {X : Scheme.{u}} {V V' : X.Opens} (h : V ≤ V')
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (hK : IsZero (L((V'.ι)^*⟦Λ⟧).obj K)) : IsZero (L((V.ι)^*⟦Λ⟧).obj K) :=
  ((leftDerivedUpperStarCompOfEq Λ (X.homOfLE_ι h)).app K).isZero_iff.2
    (L((X.homOfLE h)^*⟦Λ⟧).map_isZero hK)

/-- **Restriction of an extension by zero to the inverse image of an open**: for morphisms
`s : X ⟶ Y`, `t : Y ⟶ Z`, an open immersion `a : P ⟶ Z` and an open `U ⊆ P` such that
`L(U.ι)^* M` is dualizable, the derived pullback of `Ls^* Lt^* D(a_!) M` to the open
`(s ≫ t)⁻¹(a(U)) ⊆ X` is dualizable: it is the derived pullback of `L(U.ι)^* M` along the
induced morphism `(s ≫ t)⁻¹(a(U)) ⟶ U`. -/
theorem isDualizable_upperStar_preimage_opensRange {X Y Z P : Scheme.{u}} (s : X ⟶ Y)
    (t : Y ⟶ Z) (a : P ⟶ Z) [IsOpenImmersion a] (U : P.Opens)
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology P) Ab.{u + 1})
      (condensedRingObj Λ P)))
    (hM : IsDualizable (L((U.ι)^*⟦Λ⟧).obj M)) :
    IsDualizable (L((((s ≫ t) ⁻¹ᵁ (U.ι ≫ a).opensRange).ι)^*⟦Λ⟧).obj
      (L((s)^*⟦Λ⟧).obj (L((t)^*⟦Λ⟧).obj ((D((a)_!open⟦Λ⟧)).obj M)))) := by
  let O := (s ≫ t) ⁻¹ᵁ (U.ι ≫ a).opensRange
  let r : (O : Scheme.{u}) ⟶ U :=
    ((s ≫ t) ∣_ (U.ι ≫ a).opensRange) ≫ (U.ι ≫ a).isoOpensRange.inv
  have hr : (r ≫ U.ι) ≫ a = O.ι ≫ (s ≫ t) := by
    rw [Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]
  exact IsDualizable.of_iso
    ((L((O.ι)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ s t).app _).symm ≪≫
      ((leftDerivedUpperStarComp Λ O.ι (s ≫ t)).app _).symm ≪≫
      Langlands.ProEtale.leftDerivedUpperStarLowerShriekIsoOfEq Λ hr M ≪≫
      (leftDerivedUpperStarComp Λ r U.ι).app M).symm)
    (IsDualizable.map L((r)^*⟦Λ⟧) hM)

end Restriction

section Specialization

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}

/-- **Twisting preserves the invertibility of the specialization map**: if `B ≅ (T ⊗ S)[1]`
and `B₁ ≅ T[1]` with `S` dualizable, and the specialization map of `B₁` is an isomorphism,
then so is the specialization map of `B`. -/
theorem isIso_nearbySpecialization_of_shift_tensor {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    {B B₁ T S : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (e : B ≅ (shiftFunctor _ (1 : ℤ)).obj (T ⊗ S)) (e₁ : B₁ ≅ (shiftFunctor _ (1 : ℤ)).obj T)
    (hS : IsDualizable S) (h₁ : IsIso (nearbySpecialization Λ (ι := ι) f B₁)) :
    IsIso (nearbySpecialization Λ (ι := ι) f B) := by
  let P := L((strictChartProjection ι f)^*⟦Λ⟧)
  have h₂ : IsIso (chartSpecialization Λ f ((shiftFunctor _ (1 : ℤ)).obj (P.obj T))) :=
    (isIso_chartSpecialization_iff_of_iso Λ f
      (P.mapIso e₁ ≪≫ (P.commShiftIso (1 : ℤ)).app T)).1 h₁
  have h₃ : IsIso (chartSpecialization Λ f (P.obj T)) :=
    (isIso_chartSpecialization_iff_of_iso Λ f
      ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app (P.obj T))).1
      (isIso_chartSpecialization_shift Λ f h₂ (-1))
  have h₄ := isIso_chartSpecialization_shift Λ f
    (isIso_chartSpecialization_tensor Λ f h₃ (IsDualizable.map P hS)) 1
  exact (isIso_chartSpecialization_iff_of_iso Λ f
    (P.mapIso e ≪≫ (P.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (Functor.Monoidal.μIso P T S).symm)).2 h₄

/-- The form of `isIso_nearbySpecialization_of_shift_tensor` after restriction along
`u : X₁ ⟶ X₂`: only the restriction of `S` needs to be dualizable. -/
theorem isIso_nearbySpecialization_upperStar_of_shift_tensor {X₁ X₂ : Scheme.{u}}
    (f₂ : X₂ ⟶ Spec (.of A)) (u : X₁ ⟶ X₂)
    {B B₁ T S : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂))}
    (e : B ≅ (shiftFunctor _ (1 : ℤ)).obj (T ⊗ S)) (e₁ : B₁ ≅ (shiftFunctor _ (1 : ℤ)).obj T)
    (hS : IsDualizable (L((u)^*⟦Λ⟧).obj S))
    (h₁ : IsIso (nearbySpecialization Λ (ι := ι) (u ≫ f₂) (L((u)^*⟦Λ⟧).obj B₁))) :
    IsIso (nearbySpecialization Λ (ι := ι) (u ≫ f₂) (L((u)^*⟦Λ⟧).obj B)) :=
  isIso_nearbySpecialization_of_shift_tensor Λ (u ≫ f₂)
    (L((u)^*⟦Λ⟧).mapIso e ≪≫ (L((u)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (Functor.Monoidal.μIso L((u)^*⟦Λ⟧) T S).symm)
    (L((u)^*⟦Λ⟧).mapIso e₁ ≪≫ (L((u)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _) hS h₁

/-- **Vanishing of vanishing cycles under twisting**: let `s ≫ t : X ⟶ Z`, opens `W ≤ W'` of
`Z`, and `B ≅ (T ⊗ S)[1]`, `B₁ ≅ T[1]` on `X` with `S` dualizable on `(s ≫ t)⁻¹(W)`. If the
vanishing cycles of `B₁` vanish over `W'`, then the vanishing cycles of `B` vanish over `W`. -/
theorem isZero_vanishingCycles_of_shift_tensor {X Y Z : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (s : X ⟶ Y) (t : Y ⟶ Z) {W W' : Z.Opens} (hW : W ≤ W')
    {B B₁ T S : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (e : B ≅ (shiftFunctor _ (1 : ℤ)).obj (T ⊗ S)) (e₁ : B₁ ≅ (shiftFunctor _ (1 : ℤ)).obj T)
    (hS : IsDualizable (L((((s ≫ t) ⁻¹ᵁ W).ι)^*⟦Λ⟧).obj S))
    (h₁ : IsZero (L((Scheme.Opens.ι ((((traitNearbyModel ι f).i ≫
      (strictChartProjection ι f ≫ s)) ≫ t) ⁻¹ᵁ W'))^*⟦Λ⟧).obj
        (vanishingCycles Λ (ι := ι) f B₁))) :
    IsZero (L((Scheme.Opens.ι ((((traitNearbyModel ι f).i ≫
      (strictChartProjection ι f ≫ s)) ≫ t) ⁻¹ᵁ W))^*⟦Λ⟧).obj
        (vanishingCycles Λ (ι := ι) f B)) := by
  have hV := preimage_eq_opensRange_strictChartSpecialMap ι f s t W
  have h₂ := isZero_leftDerivedUpperStar_ι_of_le Λ (Scheme.Hom.preimage_mono _ hW) _ h₁
  exact (isZero_upperStar_vanishingCycles_iff Λ ((s ≫ t) ⁻¹ᵁ W).ι rfl _ hV B).2
    (isIso_nearbySpecialization_upperStar_of_shift_tensor Λ f _ e e₁ hS
      ((isZero_upperStar_vanishingCycles_iff Λ ((s ≫ t) ⁻¹ᵁ W).ι rfl _ hV B₁).1 h₂))

end Specialization

/-- **Vanishing over the lisse locus at infinity from the constant coefficient case**
(a bounded-complex version of Laumon 1987, (2.3.3.1)(i), printed p. 161):
`InfiniteFourierUnitVanishingStatement` implies `InfiniteFourierLisseVanishingStatement`. -/
theorem infiniteFourierLisseVanishingReduction :
    InfiniteFourierLisseVanishingReductionStatement.{u} := by
  intro hE k _ _ ℓ _ _ ψ hψ K U hK
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  exact isZero_vanishingCycles_of_shift_tensor (Profinite.padicAlgClRingObj ℓ)
    (ι := endStrictRingHom k)
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (fourierCompletedSourceProjection (k := k))
    (opensRange_ι_comp_le_top (fourierDualChart k).left U)
    (infiniteFourierChartKernelUnitTensorIso ℓ ψ K) (infiniteFourierChartKernelUnitShiftIso ℓ ψ)
    (isDualizable_upperStar_preimage_opensRange (Profinite.padicAlgClRingObj ℓ) _ _
      (fourierDualChart k).left U K.obj
      (Langlands.ProEtale.isDualizable_leftDerivedUpperStar_ι_of_isAdicLisseSheaf ℓ K U hK))
    (hE k ℓ ψ hψ)

end Langlands.Henniart.Laumon
