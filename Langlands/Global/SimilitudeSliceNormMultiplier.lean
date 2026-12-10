import Langlands.Global.SimilitudeCharacterSlice
import Langlands.Global.SimilitudeNormMultiplierCharacter

/-! # The norm-multiplier maps on the real similitude slices -/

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
local notation "μ" => SchemeModel.multiplier b σ

section Pullback

variable {H : GroupScheme (Spec (CommRingCat.of ℚ))} (f : SchemeModel.groupScheme b σ ⟶ H)
  (χ : AlgebraicCharacter ℚ H)

private def pullbackCharacterSliceEquiv (hχ : f ≫ χ = μ) :
    characterNormOne ℚ G (f ≫ χ) ≃ₜ* σ.SlicePoints :=
  have h (x : AdelicGroupPoints ℚ G) :
      characterNorm ℚ G (f ≫ χ) x = characterNorm ℚ G μ x :=
    congrArg (fun c => characterNorm ℚ G c x) hχ
  let e : characterNormOne ℚ G (f ≫ χ) ≃ₜ* characterNormOne ℚ G μ :=
    { toFun := fun x => ⟨x, (h x).symm.trans x.property⟩
      invFun := fun x => ⟨x, (h x).trans x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  e.trans (σ.characterNormOneSliceEquiv b)

/-- A scheme map pulling a character back to the multiplier induces a continuous
homomorphism from the slice to the target character norm kernel. -/
def sliceMapOfCharacter (hχ : f ≫ χ = μ) : σ.SlicePoints →ₜ* characterNormOne ℚ H χ :=
  (mapCharacterNormOne ℚ G H f χ).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (σ.pullbackCharacterSliceEquiv b f χ hχ).symm)

variable (hχ : f ≫ χ = SchemeModel.multiplier b σ)

theorem isOpenMap_sliceMapOfCharacter (hopen : IsOpenMap (AdelicGroupPoints.map ℚ G H f)) :
    IsOpenMap (σ.sliceMapOfCharacter b f χ hχ) :=
  (isOpenMap_mapCharacterNormOne ℚ G H f χ hopen).comp
    (σ.pullbackCharacterSliceEquiv b f χ hχ).symm.isOpenMap

set_option maxHeartbeats 1000000 in
/-- On the rational slice the map is the rational scheme map followed by the diagonal. -/
theorem sliceMapOfCharacter_rational (x : RationalGroupPoints ℚ G) :
    σ.sliceMapOfCharacter b f χ hχ (σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x)) =
      rationalCharacterNormOne ℚ H χ ((G).affinePointsTarget f (CommAlgCat.of ℚ ℚ) x) := by
  let e := σ.pullbackCharacterSliceEquiv b f χ hχ
  have h : e (rationalCharacterNormOne ℚ G (f ≫ χ) x) =
      σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x) :=
    σ.characterNormOneSliceEquiv_rational b x
  change mapCharacterNormOne ℚ G H f χ (e.symm _) = _
  rw [← h, ContinuousMulEquiv.symm_apply_apply]
  exact mapCharacterNormOne_rational ℚ G H f χ x

/-- Coverage of rational cosets on the full adelic groups passes to the slice map. -/
theorem exists_mul_sliceMapOfCharacter_inv_mem_rationalSubgroup
    (hcover : ∀ y : AdelicGroupPoints ℚ H, ∃ x : AdelicGroupPoints ℚ G,
      y * (AdelicGroupPoints.map ℚ G H f x)⁻¹ ∈ rationalSubgroup ℚ H)
    (y : characterNormOne ℚ H χ) :
    ∃ x : σ.SlicePoints,
      y * (σ.sliceMapOfCharacter b f χ hχ x)⁻¹ ∈ rationalCharacterNormOneSubgroup ℚ H χ := by
  obtain ⟨x, hx⟩ := exists_mul_mapCharacterNormOne_inv_mem_rationalSubgroup ℚ G H f χ hcover y
  let e := σ.pullbackCharacterSliceEquiv b f χ hχ
  refine ⟨e x, ?_⟩
  change y * (mapCharacterNormOne ℚ G H f χ (e.symm (e x)))⁻¹ ∈ _
  simpa only [ContinuousMulEquiv.symm_apply_apply] using hx

end Pullback

section SecondKind

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

/-- The norm-one group of the multiplier character of the common target. -/
abbrev rationalNormMultiplierNormOne :=
  characterNormOne ℚ (σ.rationalNormMultiplierGroupScheme hσ) (σ.rationalNormMultiplierCharacter hσ)

/-- The reduced norm and multiplier on the slice of the original involution. -/
def rationalNormMultiplierSliceMap : σ.SlicePoints →ₜ* σ.rationalNormMultiplierNormOne hσ :=
  σ.sliceMapOfCharacter b (σ.rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierCharacter hσ) (σ.rationalNormMultiplierHom_comp_character b hσ)

/-- The reduced norm and multiplier on the slice of a hermitian twist, with the same target. -/
def rationalTwistNormMultiplierSliceMap (a : Bˣ) (ha : σ (a : B) = a) :
    (σ.hermitianTwist a ha).SlicePoints →ₜ* σ.rationalNormMultiplierNormOne hσ :=
  (σ.hermitianTwist a ha).sliceMapOfCharacter b (σ.rationalTwistNormMultiplierHom b hσ a ha)
    (σ.rationalNormMultiplierCharacter hσ) (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)

end SecondKind

end Langlands.Shimura.AlgebraInvolution
