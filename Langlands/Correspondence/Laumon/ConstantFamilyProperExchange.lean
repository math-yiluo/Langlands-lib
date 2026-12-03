import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents

/-!
# Proper pushforward and vanishing cycles on strict charts

The specialization exchange identifies the pushforward of a specialization map with the
specialization of the pushforward, up to the two proper exchange isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {κ : Type u} [Field κ]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing κ}
  {ι₂ : A₂ →+* endStrictRing κ} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)}
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
local notation "DΛ(" X ")" => DerivedCategory
  (CategoryTheory.Mod _ (condensedRingObj Λ X))

private theorem isIso_of_square {C : Type*} [Category* C] {P Q R S : C}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : P ⟶ S} {d : S ⟶ R}
    (h : a ≫ b = c ≫ d) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) :
    IsIso d :=
  IsIso.of_isIso_fac_left h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The special-fibre pushforward of the vanishing cycles is zero when specialization of the
pushforward complex and the two proper exchange components are invertible. -/
theorem isZero_rightDerivedLowerStar_chartVanishingCycles_of_isIso_components
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DΛ(strictChart ι₁ f₁))
    (hb : IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K))
    (hc : IsIso ((φ.pushforwardExchange Λ).app K))
    (h : IsIso (chartSpecialization Λ f₂ (R((a)_*⟦Λ⟧).obj K))) :
    IsZero (R((a')_*⟦Λ⟧).obj (chartVanishingCycles Λ f₁ K)) := by
  let F := R((a')_*⟦Λ⟧)
  have hT := F.map_distinguished (chartVanishingTriangle Λ f₁ K)
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f₁ K))
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).2
    (isIso_of_square (chartSpecialization_pushforwardExchange Λ f₁ f₂ φ hφ sq K) h hc hb)

omit [MonObj Λ] [IsCommMonObj Λ]

variable [IsDiscreteValuationRing (endStrictRing κ)]
  [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
  [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
  [IsProper a] (ℓ : ℕ) [Fact ℓ.Prime]
local notation "𝐐" => Profinite.padicAlgClRingObj ℓ
local notation "D𝐐(" X ")" => DerivedCategory
  (CategoryTheory.Mod _ (condensedRingObj 𝐐 X))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For rational ℓ-adic coefficients, proper exchange gives zero special-fibre pushforward of
the vanishing cycles when the specialization of the pushforward complex is invertible. -/
theorem isZero_rightDerivedLowerStar_chartVanishingCycles_of_isIso
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : D𝐐(strictChart ι₁ f₁)) (hK : boundedConstructible (condensedRingObj 𝐐 _) K)
    (h : IsIso (chartSpecialization 𝐐 f₂ (R((a)_*⟦𝐐⟧).obj K))) :
    IsZero (R((a')_*⟦𝐐⟧).obj (chartVanishingCycles 𝐐 f₁ K)) := by
  obtain ⟨hb, hc⟩ := isIso_properExchange_components_padicAlgCl ℓ hφ hi hε K hK
  have hr := isZero_rightDerivedLowerStar_chartVanishingCycles_of_isIso_components
    𝐐 φ hφ hi.toCommSq K (by cast_proofs hb) (by cast_proofs hc) h
  cast_proofs hr

end Langlands.Henniart.Laumon
