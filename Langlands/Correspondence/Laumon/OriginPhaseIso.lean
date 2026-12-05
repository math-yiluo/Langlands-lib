import Langlands.Correspondence.Laumon.OriginPhaseParts

/-!
# The isomorphism part of the finite-origin phase

`localFourierOriginPhaseIso_of_inputs` proves `LocalFourierOriginPhaseIso` from the specialization
triangle of the origin restriction, the chart exchanges of `K` and of the constant complex
`originConstantComplex K`, the shift comparison `θ`, and `InfiniteFourierLisseVanishingStatement`.
The Markdown page describes the argument.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon



section Iso

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 1000000 in
/-- **The isomorphism part of the finite-origin phase.** For the data of
`IsLocalFourierOriginPhase` satisfying its three conditions, the map `d` is an isomorphism,
assuming the vanishing of the vanishing cycles of the kernel at infinity over the lisse locus and
chart exchanges for every input. -/
theorem localFourierOriginPhaseIso_of_inputs (hL : InfiniteFourierLisseVanishingStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (T : LocalFourierSystem k) (U : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (endTrait k .zero)))
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (hX : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, ∃ t : LocalFourierChartExchange ℓ ψ .zeroInfinity K,
      IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧)
    (htri : IsTraitSpecializationTriangle Λ U (localFourierOriginRestriction ℓ K) h h₀)
    (ht : IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t)
    (hθ : IsChartVanishingShift Λ (localFourierChart k)
      (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) 2 θ) :
    LocalFourierOriginPhaseIso ℓ ψ T bc K h h₀ V c t θ := by
  obtain ⟨t'', ht''⟩ := hX (originConstantComplex ℓ K)
  have hi₁ : IsIso t''.hom₁ := by
    rw [ht''.1]
    exact NatIso.hom_app_isIso _ _
  let : ((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).nearbyCycles Λ).CommShift ℤ :=
    inferInstanceAs ((L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).ε)^*⟦Λ⟧) ⋙
      R(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).j)_*⟦Λ⟧) ⋙
      L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧)).CommShift ℤ)
  have : ((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).nearbyCycles Λ).IsTriangulated :=
    inferInstanceAs ((L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).ε)^*⟦Λ⟧) ⋙
      R(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).j)_*⟦Λ⟧) ⋙
      L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧)).IsTriangulated)
  let instLi : ((L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧) : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
        (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤
      DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) (localFourierChart k)))))).CommShift ℤ :=
    inferInstanceAs (L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧).CommShift ℤ)
  have hLi : ((L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧) : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
        (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤
      DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) (localFourierChart k)))))).IsTriangulated :=
    inferInstanceAs (L(((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i)^*⟦Λ⟧).IsTriangulated)
  unfold LocalFourierOriginPhaseIso
  refine (isIso_map_map_map_app_comp _ _ _ _ _ _ ?_ _ (isIso_iso_hom' _) _
    (isIso_hom_app' _ _))
  intro eg
  refine isIso_map_comp₃ _ _ _ _ ht.2.2 ?_ hθ.1
  refine (isIso_map_hom₃_of_exists _ (chosenCoconeTriangle_distinguished _)
    (chosenCoconeTriangle_distinguished _) (T.2.1.1 _ _) ?_ ?_)
  · refine (isIso_map_map_localFourierStrictKernelIso_origin ℓ ψ bc K _ _ _ ?_)
    refine (isIso_map_map_originQuotient ℓ ψ K h h₀ V c _ _ (instG := instLi)
      (hG := hLi) htri.1 ?_)
    refine (isZero_map_map_of_localFourierStrictKernelIso ℓ ψ bc
      (originConstantComplex ℓ K) (originConstantRestrictionIso ℓ K).symm _ _ ?_)
    exact (isZero_obj_of_isIso_map _ _ t''.hom₁ hi₁
      (isZero_infiniteFourierChartKernel_special ℓ ψ (originConstantComplex ℓ K)))
  · refine (isIso_map_map_localFourierStrictKernelIso_origin ℓ ψ bc K _ _ _ ?_)
    refine (isIso_map_map_originQuotient ℓ ψ K h h₀ V c _ _ htri.1 ?_)
    refine (isZero_map_map_of_localFourierStrictKernelIso ℓ ψ bc
      (originConstantComplex ℓ K) (originConstantRestrictionIso ℓ K).symm _ _ ?_)
    refine (isZero_map_obj₂ _ (T := chartVanishingTriangle Λ (localFourierChart k) _)
      (chosenCoconeTriangle_distinguished _) ?_ ?_)
    · exact (isZero_obj_of_isIso_map _ _ t''.hom₁ hi₁
        (isZero_infiniteFourierChartKernel_special ℓ ψ (originConstantComplex ℓ K)))
    · exact (isZero_obj_of_isIso_comp _ _ _ eg t''.hom₃ ht''.2.2
        (isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar ℓ hL ψ hψ
          (originStalkComplex ℓ K)))

end Iso

end Langlands.Henniart.Laumon
