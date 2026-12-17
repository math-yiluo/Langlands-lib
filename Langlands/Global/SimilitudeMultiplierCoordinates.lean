import Langlands.Global.SimilitudeMultiplierQuotient
import Langlands.Global.SimilitudeSliceNormMultiplierComponents

/-! # Coordinates for the multiplier on a similitude slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)

local notation "Ai" => InfiniteAdeles ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "eℝ" => RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
local notation "G" => SchemeModel.groupScheme b σ
local notation "χ" => SchemeModel.multiplier b σ

/-- The target coordinates recover the real and finite multipliers of each slice point. -/
structure HasSliceMultiplierCoordinates {Q : Type*} [Group Q] (p : σ.SlicePoints →* Q)
    (j : Q → ℝˣ × Afˣ) : Prop where
  injective : Function.Injective j
  apply : ∀ g, j (p g) = (Points.multiplier σ ℝ g.1.val, Points.multiplier σ Af g.2)

section Coordinates
omit [Module.Finite ℚ B]

variable {σ} {Q : Type*} [Group Q] {p : σ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ}

theorem HasSliceMultiplierCoordinates.one (h : HasSliceMultiplierCoordinates σ p j) :
    j 1 = (1,1) := by
  rw [← p.map_one, h.apply]
  exact Prod.ext (_root_.map_one (Points.multiplier σ ℝ)) (_root_.map_one (Points.multiplier σ Af))

theorem HasSliceMultiplierCoordinates.mem_ker (h : HasSliceMultiplierCoordinates σ p j)
    (g : σ.SlicePoints) : g ∈ p.rangeRestrict.ker ↔
      Points.multiplier σ ℝ g.1.val = 1 ∧ Points.multiplier σ Af g.2 = 1 := by
  change (p.rangeRestrict g = 1) ↔ _
  rw [Subtype.ext_iff]
  change p g = 1 ↔ _
  rw [← h.injective.eq_iff, h.apply, h.one, Prod.mk.injEq]

/-- On a product with real multiplier one, the image depends only on the
finite multipliers, as soon as the real factor is nonempty. -/
theorem HasSliceMultiplierCoordinates.image_prod (h : HasSliceMultiplierCoordinates σ p j)
    {U : Set σ.realSlice} (hu : U.Nonempty) (hU : ∀ x ∈ U, Points.multiplier σ ℝ x.val = 1)
    (K : Set σ.FiniteAdelicPoints) :
    p '' (U ×ˢ K) = j ⁻¹' ({1} ×ˢ (Points.multiplier σ Af '' K)) := by
  ext y
  constructor
  · rintro ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
    rw [Set.mem_preimage, h.apply]
    exact ⟨hU x hx, z, hz, rfl⟩
  · rintro ⟨hy,z,hz,he⟩
    obtain ⟨x,hx⟩ := hu
    refine ⟨(x,z),⟨hx,hz⟩,h.injective ?_⟩
    rw [h.apply]
    exact Prod.ext ((hU x hx).trans (Eq.symm hy)) he

end Coordinates

/-- Remove the positive scalar from the real multiplier after splitting the idele. -/
private def normalizeMultiplier (x : Aiˣ × Afˣ) : ℝˣ × Afˣ :=
  ((finiteMultiplierNormOneScale x.2 ^ 2)⁻¹ * Units.map (eℝ).symm.toAlgEquiv.toMonoidHom x.1,
    x.2)

private theorem normalizeMultiplier_injective : Function.Injective normalizeMultiplier := by
  rintro ⟨x,c⟩ ⟨y,d⟩ h
  obtain ⟨he,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (Units.map_injective (eℝ).symm.injective (mul_left_cancel he)) rfl

set_option maxHeartbeats 1300000 in
private theorem idele_components (g : AdelicGroupPoints ℚ G) :
    ideleProductEquiv ℚ (character ℚ G χ g) =
      (Units.map (eℝ).toAlgEquiv.toMonoidHom
        (Points.multiplier σ ℝ (σ.adelicPointsProductEquiv b g).1),
        Points.multiplier σ Af (σ.adelicPointsProductEquiv b g).2) := by
  let f := CommAlgCat.ofHom (AlgHom.fst ℚ Ai Af)
  let h := CommAlgCat.ofHom (AlgHom.snd ℚ Ai Af)
  apply Prod.ext
  · have hf : (ideleProductEquiv ℚ (character ℚ G χ g)).1 =
        characterUnits ℚ G χ (CommAlgCat.of ℚ Ai) (infinite ℚ G g) :=
      (characterUnits_naturality ℚ G χ f g).symm
    change (ideleProductEquiv ℚ (character ℚ G χ g)).1 = _
    rw [hf, σ.characterUnits_schemeMultiplier]
    let x := SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ Ai) (infinite ℚ G g)
    change Points.multiplier σ Ai x = Units.map (eℝ).toAlgEquiv.toMonoidHom
      (Points.multiplier σ ℝ (σ.pointsMap (eℝ).symm.toAlgEquiv.toAlgHom x))
    apply Units.ext
    exact ((eℝ).toAlgEquiv.apply_symm_apply (Points.multiplier σ Ai x).val).symm
  · have hh : (ideleProductEquiv ℚ (character ℚ G χ g)).2 =
        characterUnits ℚ G χ (CommAlgCat.of ℚ Af) (AdelicGroupPoints.finite ℚ G g) :=
      (characterUnits_naturality ℚ G χ h g).symm
    change (ideleProductEquiv ℚ (character ℚ G χ g)).2 = _
    rw [hh, σ.characterUnits_schemeMultiplier]
    rfl

set_option maxHeartbeats 850000 in
private theorem product_slice_lift (g : σ.SlicePoints) :
    σ.adelicPointsProductEquiv b (((σ.characterNormOneSliceEquiv b).symm g).val) =
      (σ.realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier σ Af g.2)) * g.1.val,
        g.2) := by
  let e := σ.characterNormOneSliceEquiv b
  have h (x : characterNormOne ℚ (SchemeModel.groupScheme b σ) (SchemeModel.multiplier b σ)) :
      ((σ.adelicNormOneSliceEquiv).symm (e x)).val = σ.adelicPointsProductEquiv b x.val := by
    change (σ.adelicNormOneSliceEquiv.symm
      (σ.adelicNormOneSliceEquiv ⟨σ.adelicPointsProductEquiv b x.val, _⟩)).val = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hlift := (h (e.symm g)).symm
  rw [ContinuousMulEquiv.apply_symm_apply] at hlift
  exact hlift

private theorem normalizeMultiplier_slice_lift (g : σ.SlicePoints) :
    normalizeMultiplier (ideleProductEquiv ℚ (character ℚ G χ
      ((σ.characterNormOneSliceEquiv b).symm g).val)) =
      (Points.multiplier σ ℝ g.1.val, Points.multiplier σ Af g.2) := by
  rw [σ.idele_components b, σ.product_slice_lift b]
  have h (u : ℝˣ) : Units.map (eℝ).symm.toAlgEquiv.toMonoidHom
      (Units.map (eℝ).toAlgEquiv.toMonoidHom u) = u :=
    Units.ext ((eℝ).symm_apply_apply u.val)
  simp only [normalizeMultiplier, h, _root_.map_mul, multiplier_realScalarPoint, inv_mul_cancel_left]

local notation "Aℚ" => CommAlgCat.of ℚ (AdeleRing (𝓞 ℚ) ℚ)
local notation "units" => Gm.affineUnitsEquiv (CommRingCat.of ℚ) Aℚ

private theorem multiplier_components_of_character {H : GroupScheme (Spec (CommRingCat.of ℚ))}
    (f : G ⟶ H) (c : AlgebraicCharacter ℚ H) (hf : f ≫ c = χ) (g : σ.SlicePoints) :
    normalizeMultiplier (ideleProductEquiv ℚ (units (characterOnNormOne c
      (σ.sliceMapOfCharacter b f c hf g)))) =
      (Points.multiplier σ ℝ g.1.val, Points.multiplier σ Af g.2) := by
  let x := ((σ.characterNormOneSliceEquiv b).symm g).val
  change normalizeMultiplier (ideleProductEquiv ℚ
    (characterUnits ℚ H c Aℚ ((G).affinePointsTarget f Aℚ x))) = _
  rw [← characterUnits_comp, hf]
  exact σ.normalizeMultiplier_slice_lift b g

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)
local notation "π" => σ.sliceTargetMultiplier hσ
local notation "Q" => σ.sliceMultiplierQuotient hσ

/-- Recover the multiplier pair on the slice by normalizing the idelic multiplier. -/
def sliceMultiplierCoordinates (y : Q) : ℝˣ × Afˣ :=
  normalizeMultiplier (ideleProductEquiv ℚ (units (QuotientGroup.kerLift (π).toMonoidHom y)))

theorem sliceMultiplierCoordinates_injective : Function.Injective (σ.sliceMultiplierCoordinates hσ) :=
  normalizeMultiplier_injective.comp ((ideleProductEquiv ℚ).injective.comp
    ((units).injective.comp (QuotientGroup.kerLift_injective (π).toMonoidHom)))

theorem hasSliceMultiplierCoordinates_sliceMultiplierMap :
    HasSliceMultiplierCoordinates σ (σ.sliceMultiplierMap hσ b) (σ.sliceMultiplierCoordinates hσ) :=
  ⟨σ.sliceMultiplierCoordinates_injective hσ,
    σ.multiplier_components_of_character b (σ.rationalNormMultiplierHom b hσ) _
      (σ.rationalNormMultiplierHom_comp_character b hσ)⟩

variable (a : Bˣ) (ha : σ (a : B) = a)
local notation "τ" => σ.hermitianTwist a ha

theorem hasSliceMultiplierCoordinates_twistSliceMultiplierMap :
    HasSliceMultiplierCoordinates τ (σ.twistSliceMultiplierMap hσ b a ha)
      (σ.sliceMultiplierCoordinates hσ) :=
  ⟨σ.sliceMultiplierCoordinates_injective hσ,
    (τ).multiplier_components_of_character b (σ.rationalTwistNormMultiplierHom b hσ a ha) _
      (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)⟩

end Langlands.Shimura.AlgebraInvolution
