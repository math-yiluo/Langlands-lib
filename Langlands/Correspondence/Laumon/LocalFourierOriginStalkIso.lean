import Langlands.Correspondence.Laumon.LocalFourierOriginStalkMap

/-!
# The comparison of stalks at the origin is an isomorphism

`isIso_localFourierOriginStalkMap`: when the cone of `q : K|_{T₀}[-1] ⟶ j₀! V` is pulled back
along `b : T₀ ⟶ Spec k`, the comparison `localFourierOriginStalkMap` of stalks at the origin of the
chart at `∞'` is an isomorphism. The transformed kernel of the pulled-back cone has no vanishing
cycles at the closed pair, by `InfiniteFourierLisseVanishingStatement` applied to the constant
complex on the fibre of `K` at the origin, as in Fu (2014), Lemma 4.1.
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
/-- **The comparison at the origin is an isomorphism** when the cone of `q` is pulled back along
`b : T₀ ⟶ Spec k`: for a distinguished triangle `Lb^* P ⟶ K|_{T₀}[-1] ⟶ j₀! V ⟶ Lb^* P[1]` with
second arrow `q`, assuming the vanishing of the vanishing cycles of the kernel at infinity over
the lisse locus and chart exchanges for every input. -/
theorem isIso_localFourierOriginStalkMap (hL : InfiniteFourierLisseVanishingStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (T : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (hX : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, ∃ t : LocalFourierChartExchange ℓ ψ .zeroInfinity K,
      IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))
    (a : L((endTraitBase k)^*⟦Λ⟧).obj P ⟶
      ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧)
    (q : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) ⟶
      (L((endTraitBase k)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧)
    (htri : Triangle.mk a q c ∈ distTriang _)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧)
    (ht : IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t)
    (hθ : IsChartVanishingShift Λ (localFourierChart k)
      (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) 2 θ) :
    IsIso (localFourierOriginStalkMap ℓ ψ T bc K V q t θ) := by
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
  unfold localFourierOriginStalkMap localFourierOriginStalkMapOf
  refine (isIso_map_map_map_app_comp _ _ _ _ _ _ ?_ _ (isIso_iso_hom' _) _
    (isIso_hom_app' _ _))
  intro eg
  refine isIso_map_comp₃ _ _ _ _ ht.2.2 ?_ hθ.1
  refine (isIso_map_hom₃_of_exists _ (chosenCoconeTriangle_distinguished _)
    (chosenCoconeTriangle_distinguished _) (T.2.1.1 _ _) ?_ ?_)
  · refine isIso_map_map_localFourierStrictKernelIso_of_pulledBack ℓ ψ bc K V P a q c htri _ _
      (instG := instLi) (hG := hLi) ?_
    exact (isZero_obj_of_isIso_map _ _ t''.hom₁ hi₁
      (isZero_infiniteFourierChartKernel_special ℓ ψ (originConstantComplex ℓ K)))
  · refine isIso_map_map_localFourierStrictKernelIso_of_pulledBack ℓ ψ bc K V P a q c htri _ _ ?_
    refine (isZero_map_obj₂ _ (T := chartVanishingTriangle Λ (localFourierChart k) _)
      (chosenCoconeTriangle_distinguished _) ?_ ?_)
    · exact (isZero_obj_of_isIso_map _ _ t''.hom₁ hi₁
        (isZero_infiniteFourierChartKernel_special ℓ ψ (originConstantComplex ℓ K)))
    · exact (isZero_obj_of_isIso_comp _ _ _ eg t''.hom₃ ht''.2.2
        (isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar ℓ hL ψ hψ
          (originStalkComplex ℓ K)))

end Iso

end Langlands.Henniart.Laumon
