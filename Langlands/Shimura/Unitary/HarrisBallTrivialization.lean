import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Shimura.Unitary.HarrisUnitaryBall
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # The ball and compact coordinates of the Harris unitary group -/

noncomputable section

open MeasureTheory
open scoped NNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "B" => HarrisNegativeBall r
local notation "o" => harrisBallOrigin r
local notation "s" => (harrisBallSection I d : B → G)

omit [Fintype I] in
/-- The lift given by reflection is an involution. -/
theorem harrisBallSection_inv (z : B) : (s z)⁻¹ = s z := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change ((if i = d then _ else 1 : Aˣ)⁻¹ : Aˣ).val =
    ((if i = d then _ else 1 : Aˣ) : A)
  split_ifs
  · rfl
  · simp

omit [Fintype I] in
private theorem harrisBallCompact_mem (g : G) : (s (g • o))⁻¹ * g ∈ K := by
  rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff, mul_smul]
  calc
    (s (g • o))⁻¹ • (g • o) = (s (g • o))⁻¹ • (s (g • o) • o) :=
      congrArg ((s (g • o))⁻¹ • ·) (harrisBallSection_smul_origin (g • o)).symm
    _ = o := inv_smul_smul _ _

omit [Fintype I] in
private theorem harrisBallTrivialization_smul_origin (z : B) (k : K) :
    (s z * (k : G)) • o = z := by
  rw [mul_smul, show (k : G) • o = o by
    rw [← MulAction.mem_stabilizer_iff, ← harrisUnitaryCompact_eq_ballStabilizer]
    exact k.property, harrisBallSection_smul_origin]

variable (I d) in
set_option maxHeartbeats 1000000 in
/-- The group is homeomorphic to the negative-line ball times the compact stabilizer. -/
def harrisBallTrivialization : B × K ≃ₜ G where
  toFun p := s p.1 * (p.2 : G)
  invFun g := (g • o, ⟨(s (g • o))⁻¹ * g, harrisBallCompact_mem g⟩)
  left_inv := by
    rintro ⟨z, k⟩
    have hz := harrisBallTrivialization_smul_origin z k
    refine Prod.ext hz (Subtype.ext ?_)
    change (s ((s z * (k : G)) • o))⁻¹ * (s z * (k : G)) = (k : G)
    rw [hz, inv_mul_cancel_left]
  right_inv := by
    intro g
    exact mul_inv_cancel_left (s (g • o)) g
  continuous_toFun := by
    have hs : Continuous s := continuous_harrisBallSection
    have hk : Continuous (fun p : B × K => (p.2 : G)) :=
      continuous_subtype_val.comp continuous_snd
    exact (hs.comp continuous_fst).mul hk
  continuous_invFun := by
    have h : Continuous (fun g : G => g • o) :=
      continuous_harrisBallAction.comp (continuous_id.prodMk continuous_const)
    have hs : Continuous s := continuous_harrisBallSection
    have hk : Continuous (fun g : G => (s (g • o))⁻¹ * g) :=
      ((hs.comp h).inv).mul continuous_id
    exact h.prodMk (hk.subtype_mk _)

@[simp]
theorem harrisBallTrivialization_apply (z : B) (k : K) :
    harrisBallTrivialization I d (z, k) = s z * (k : G) := rfl

private theorem secondCountableTopology_harrisBallGroup : SecondCountableTopology G := by
  let : SecondCountableTopology (I → A) :=
    inferInstanceAs (SecondCountableTopology (I → Fin (r + 1) → Fin (r + 1) → ℂ))
  let : SecondCountableTopology (I → A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (I → A)ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  (μ : Measure (HarrisUnitaryGroup (r + 1) I d)) [μ.IsHaarMeasure]

/-- Left Haar measure is right invariant on the Harris unitary group. -/
theorem harrisUnitaryHaarRightInvariant : μ.IsMulRightInvariant := by
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  refine ⟨fun g => ?_⟩
  obtain ⟨⟨z, k⟩, hg⟩ := (harrisBallTrivialization I d).surjective g
  rw [harrisBallTrivialization_apply] at hg
  have hs : s z * s z = 1 := by
    calc
      s z * s z = (s z)⁻¹ * s z := congrArg (· * s z) (harrisBallSection_inv z).symm
      _ = 1 := inv_mul_cancel _
  have hsq : (Measure.modularCharacter (s z)) ^ 2 = 1 := by
    rw [pow_two, ← map_mul, hs, map_one]
  have hmod : Measure.modularCharacter (s z) = 1 :=
    (sq_eq_sq₀ zero_le zero_le).mp (hsq.trans (one_pow 2).symm)
  have hz : Measure.map (· * s z) μ = μ := by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change Measure.modularCharacter (s z) • μ = μ
    rw [hmod, one_smul]
  rw [← hg, show (· * (s z * (k : G))) = (· * (k : G)) ∘ (· * s z) by
    funext x; exact (mul_assoc x _ _).symm,
    ← Measure.map_map (measurable_mul_const _) (measurable_mul_const _), hz]
  exact CompactFactorization.map_mul_right_eq_self_of_mem μ K
    isCompact_harrisUnitaryCompact k.property

/-- Left Haar measure is invariant under inversion on the Harris unitary group. -/
theorem harrisUnitaryHaarInvInvariant : μ.IsInvInvariant := by
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let := harrisUnitaryHaarRightInvariant μ
  exact Langlands.isInvInvariant_of_isMulRightInvariant μ

end Langlands.Shimura
