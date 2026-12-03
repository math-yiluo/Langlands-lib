import Langlands.Correspondence.Laumon.FourierStrictTargetLocalization

/-!
# Invertibility of the Fourier restriction maps

The Cartesian square of the Fourier projection on the strict target gives weakly étale
base change. Its exchange isomorphism gives the finite and infinite trait comparisons,
and pulling back to the geometric generic point gives the generic comparison at infinity.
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

section Exchange

variable {κ : Type u} [Field κ] {X Y : Scheme.{u}} (p : X ⟶ Y)
  (b : Spec (.of (endRing κ)) ⟶ Y)

/-- Identifying the strict target with the strict localization makes both horizontal arrows
weakly étale. The ambient derived base change map is then invertible. -/
theorem isFourierStrictExchange_of_isPointedFourierStrictTarget [Finite κ]
    (hb : IsPointedFourierStrictTarget b) : IsFourierStrictExchange p b := by
  have : WeaklyEtale (fourierStrictTargetMap b) := by
    obtain ⟨e, he, _⟩ := hb
    rw [← he]
    infer_instance
  have sq := fourierStrictRestrictionIsPullback p b
  have : WeaklyEtale (fourierStrictSourceMap p b) :=
    MorphismProperty.of_isPullback sq.flip inferInstance
  exact ⟨inferInstance, inferInstance, fun Λ _ _ ↦ isIso_baseChangeMap_of_weaklyEtale Λ sq⟩

end Exchange

section RestrictionMaps

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

variable (ψ : AddChar k (PadicAlgCl ℓ))

/-- The finite restriction map is the exchange isomorphism after identifying the transform
with the pushforward of the shifted kernel. -/
theorem isIso_finiteFourierTraitRestrictionMap (κ : Type u) [Field κ] [Algebra k κ] [Finite κ]
    (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K) := by
  have := (isFourierStrictExchange_of_isPointedFourierStrictTarget
    (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)
    (isPointedFourierStrictTarget_finiteFourierTargetTrait a)).2.2 Λ
  unfold finiteFourierTraitRestrictionMap
  dsimp only
  apply IsIso.comp_isIso'
  · apply Functor.map_isIso
  · apply IsIso.comp_isIso'
    · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
      apply NatIso.inv_app_isIso
    · apply NatIso.isIso_app_of_isIso

/-- The restriction map at infinity is the exchange isomorphism after identifying the
compactified transform with the pushforward of the shifted kernel. -/
theorem isIso_infiniteFourierTraitRestrictionMap (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (infiniteFourierTraitRestrictionMap ℓ ψ K) := by
  have := (isFourierStrictExchange_of_isPointedFourierStrictTarget
    (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
    (isPointedFourierStrictTarget_infiniteFourierTargetTrait (k := k))).2.2 Λ
  unfold infiniteFourierTraitRestrictionMap
  dsimp only
  infer_instance

/-- The generic comparison at infinity is the geometric generic pullback of the trait
restriction, composed with the inverse comparison with the affine transform. -/
theorem isIso_infiniteFourierGenericRestrictionMap (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (infiniteFourierGenericRestrictionMap ℓ ψ K) := by
  have := isIso_infiniteFourierTraitRestrictionMap ℓ ψ K
  unfold infiniteFourierGenericRestrictionMap
  infer_instance

end RestrictionMaps

end Langlands.Henniart.Laumon
