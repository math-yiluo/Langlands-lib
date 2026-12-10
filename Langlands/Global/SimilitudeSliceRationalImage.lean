import Langlands.Global.SimilitudeAffineNormMultiplier
import Langlands.Global.SimilitudeSliceNormMultiplier

/-! # Rational images of the norm-multiplier slice maps -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)

local notation "G" => SchemeModel.groupScheme b σ

section Pullback

variable {H : GroupScheme (Spec (CommRingCat.of ℚ))} (f : SchemeModel.groupScheme b σ ⟶ H)
  (χ : AlgebraicCharacter ℚ H) (hχ : f ≫ χ = SchemeModel.multiplier b σ)

set_option maxHeartbeats 1500000 in
/-- Rational lifting on full adelic points identifies the rational image of the slice map with
the rational subgroup intersected with its range. -/
theorem map_rationalSliceSubgroup_eq_inf_range
    (hlift : ∀ (d : RationalGroupPoints ℚ H) (g : AdelicGroupPoints ℚ G),
      AdelicGroupPoints.map ℚ G H f g = rational ℚ H d →
      ∃ x : RationalGroupPoints ℚ G, (G).affinePointsTarget f (CommAlgCat.of ℚ ℚ) x = d) :
    σ.rationalSliceSubgroup.map (σ.sliceMapOfCharacter b f χ hχ).toMonoidHom =
      rationalCharacterNormOneSubgroup ℚ H χ ⊓ (σ.sliceMapOfCharacter b f χ hχ).toMonoidHom.range := by
  let q := σ.sliceMapOfCharacter b f χ hχ
  ext y
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (σ.rationalGroupPointsEquiv b).surjective r
    exact ⟨⟨_, (σ.sliceMapOfCharacter_rational b f χ hχ x).symm⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨d, rfl⟩, g, hg⟩
    have hg' := congrArg Subtype.val hg
    change AdelicGroupPoints.map ℚ G H f _ = rational ℚ H d at hg'
    obtain ⟨x, hx⟩ := hlift d _ hg'
    refine ⟨σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x), ⟨_, rfl⟩, ?_⟩
    change q (σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x)) = _
    rw [σ.sliceMapOfCharacter_rational b f χ hχ, hx]

end Pullback

section SecondKind

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "χD" => σ.rationalNormMultiplierCharacter hσ

/-- The principal rational subgroup of the multiplier norm kernel in the common target. -/
abbrev rationalNormMultiplierSubgroup : Subgroup (σ.rationalNormMultiplierNormOne hσ) :=
  rationalCharacterNormOneSubgroup ℚ D χD

/-- Every rational point in the adelic image of the norm-multiplier slice map
comes from the rational similitude subgroup. -/
theorem map_rationalSliceSubgroup_normMultiplier :
    σ.rationalSliceSubgroup.map (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom =
      σ.rationalNormMultiplierSubgroup hσ ⊓ (σ.rationalNormMultiplierSliceMap b hσ).toMonoidHom.range :=
  σ.map_rationalSliceSubgroup_eq_inf_range b (σ.rationalNormMultiplierHom b hσ) χD
    (σ.rationalNormMultiplierHom_comp_character b hσ)
    (σ.exists_rationalNormMultiplierHom_lift_of_adelic b hσ)

/-- The rational image of the twisted slice map is the same rational subgroup
intersected with the range of the twisted map. -/
theorem map_rationalSliceSubgroup_twistNormMultiplier (a : Bˣ) (ha : σ (a : B) = a) :
    (σ.hermitianTwist a ha).rationalSliceSubgroup.map
        (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom =
      σ.rationalNormMultiplierSubgroup hσ ⊓
        (σ.rationalTwistNormMultiplierSliceMap b hσ a ha).toMonoidHom.range :=
  (σ.hermitianTwist a ha).map_rationalSliceSubgroup_eq_inf_range b
    (σ.rationalTwistNormMultiplierHom b hσ a ha) χD
    (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)
    (σ.exists_rationalTwistNormMultiplierHom_lift_of_adelic b hσ a ha)

end SecondKind

end Langlands.Shimura.AlgebraInvolution
