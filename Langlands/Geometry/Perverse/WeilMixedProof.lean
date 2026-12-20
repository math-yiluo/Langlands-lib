import Langlands.Geometry.Perverse.WeilMixed

/-! # Mixedness from upper weight estimates -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ZeroObject
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ}

/-- A retract inherits the same upper weight bound in all degrees. -/
instance WeilMixed.stableUnderRetracts :
    (WeilMixed (k := k) (X := X) ι).IsStableUnderRetracts where
  of_retract h hL := by
    obtain ⟨w, hw⟩ := hL
    exact ⟨w, .of_retract h hw⟩

/-- Shifts translate the bound. When both ends of a triangle are mixed,
the maximum of their bounds works for the middle term. -/
instance WeilMixed.triangulated : (WeilMixed (k := k) (X := X) ι).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, fun b ↦
    WeilSheaf.isMixedOfWeightsAtMost_of_isZero
      ((WeilComplex.homologySheaf b).map_isZero (isZero_zero _)) _⟩
  isStableUnderShiftBy n := ⟨fun _ ⟨w, h⟩ ↦ ⟨w + n, h.shift n⟩⟩
  ext₂' T hT h₁ h₃ := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₃
    exact ⟨T.obj₂, ⟨max a b, .of_distTriang T hT (ha.mono_weight (le_max_left _ _))
      (hb.mono_weight (le_max_right _ _))⟩, ⟨Iso.refl _⟩⟩

/-- Mixed Weil complexes are stable under retracts, triangulated operations and
compactly supported direct image. Mixedness can be tested on complementary pieces. -/
theorem weilMixed : WeilMixedStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro U Z _ _ _ _ j _ _ _ i _ _ hij K
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨⟨w, hw.upperStar j⟩, ⟨w, hw.upperStar i⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨max a b, .of_openClosed hij
        (.derivedLowerShriek_of_isOpenImmersion j (ha.mono_weight (le_max_left _ _)))
        (.derivedLowerStar_of_isClosedImmersion i (hb.mono_weight (le_max_right _ _)))⟩
  · rintro Y _ _ _ _ f _ _ _ _ K ⟨w, hw⟩
    exact ⟨w, hw.derivedLowerShriek f⟩

end Langlands.Geometry.Perverse
