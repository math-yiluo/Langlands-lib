import Langlands.Representation.Shahidi.EqualRankLowerCellIntegral
import Langlands.Group.GL.RankOneDeterminant

/-! # Character reductions for the rank-one local coefficient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

local notation "G" => GeneralLinear 1 F.Carrier
local notation "h" => Nat.zero_lt_one
local notation "D" => twoBlocks 1 1 h h

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear 1 F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear 1 F.Carrier) V₂)

local notation "ρ" => pairRepresentation h h π₁ π₂

private theorem scalarAction_rankOne {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) {ω : F.Carrierˣ →* ℂˣ}
    (hω : Classification.HasScalarCharacter π GeneralLinear.scalar ω) (g : G) (v : V) :
    π g v = (ω (determinant g) : ℂ) • v := by
  have he := hω (determinant g) v
  rwa [scalar_determinant_rankOne] at he

variable {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
  (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
  (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)

include hω₁ hω₂

set_option maxHeartbeats 1300000 in
private theorem rankOnePair_scalarAction (m : (D).Levi F.Carrier)
    (x : PiTensorProduct ℂ (pairCarrier V₁ V₂)) :
    ρ m x = ((ω₁ (determinant (m 0)) : ℂ) * (ω₂ (determinant (m 1)) : ℂ)) • x := by
  let c : Fin 2 → ℂ := ![(ω₁ (determinant (m 0)) : ℂ), (ω₂ (determinant (m 1)) : ℂ)]
  have he : ρ m = (c 0 * c 1) • LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, BlockShape.blockTensor_tprod]
    have hv (i : Fin 2) :
        pairFamily π₁ π₂ i (m i) (v i) = c i • v i := by
      fin_cases i
      · exact scalarAction_rankOne F π₁ hω₁ (m 0) (v 0)
      · exact scalarAction_rankOne F π₂ hω₂ (m 1) (v 1)
    simp only [hv, MultilinearMap.map_smul_univ, Fin.prod_univ_two]
  exact DFunLike.congr_fun he x

set_option maxHeartbeats 1700000 in
/-- On the product of two rank-one scalar actions, a nonzero linear
functional is a smooth testing functional. -/
def rankOnePairSmoothTest (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (Λ : PiTensorProduct ℂ (pairCarrier V₁ V₂) →ₗ[ℂ] ℂ)
    (x : PiTensorProduct ℂ (pairCarrier V₁ V₂)) (hx : Λ x ≠ 0) : SmoothDual ρ :=
  ⟨Λ, by
    obtain ⟨K, hK⟩ := isSmooth_pairRepresentation h h h₁ h₂ x
    have hc (m : K.toSubgroup) :
        (ω₁ (determinant ((m : (D).Levi F.Carrier) 0)) : ℂ) *
          (ω₂ (determinant ((m : (D).Levi F.Carrier) 1)) : ℂ) = 1 := by
      apply mul_right_cancel₀ hx
      have he := congrArg (fun v => Λ v) ((rankOnePair_scalarAction F π₁ π₂ hω₁ hω₂ m x).symm.trans (hK m))
      simpa only [map_smul, smul_eq_mul, one_mul] using he
    refine ⟨K, fun m => LinearMap.ext fun v => ?_⟩
    change Λ (ρ ((m⁻¹ : K.toSubgroup) : (D).Levi F.Carrier) v) = Λ v
    rw [rankOnePair_scalarAction F π₁ π₂ hω₁ hω₂, hc m⁻¹, one_smul]⟩

@[simp]
theorem rankOnePairSmoothTest_val (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (Λ : PiTensorProduct ℂ (pairCarrier V₁ V₂) →ₗ[ℂ] ℂ)
    (x : PiTensorProduct ℂ (pairCarrier V₁ V₂)) (hx : Λ x ≠ 0) :
    (rankOnePairSmoothTest F π₁ π₂ hω₁ hω₂ h₁ h₂ Λ x hx).val = Λ := rfl

/-- In rank one the two normalized evaluations give the ratio of
the inducing characters at the determinant. -/
theorem equalRankExchangeMellinKernel_rankOne (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂) (hℓ₁ : ℓ₁ v₁ = 1) (hℓ₂ : ℓ₂ v₂ = 1)
    (g : G) :
    equalRankExchangeMellinKernel F 0 π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g =
      ((T).determinantComplexPower 1 s g : ℂ) *
        ((ω₁ (determinant g) / ω₂ (determinant g) : ℂˣ) : ℂ) := by
  simp only [equalRankExchangeMellinKernel, scalarAction_rankOne F π₁ hω₁,
    scalarAction_rankOne F π₂ hω₂, map_smul, smul_eq_mul, hℓ₁, hℓ₂, mul_one,
    map_inv, Units.val_inv_eq_inv_val, Units.val_mul, div_eq_mul_inv, mul_assoc]

end Langlands.Shahidi
