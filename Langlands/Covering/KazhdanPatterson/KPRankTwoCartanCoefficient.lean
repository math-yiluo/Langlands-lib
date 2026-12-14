import Langlands.Covering.KazhdanPatterson.KPRankTwoCartanMean
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnitaryCoefficient

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa Multiplicative Conductor
open scoped ComplexConjugate

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E C V : Type} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ E V}

local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) 1
local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "X" => Multiplicative (Fin 2 → ℤ) →* ℂˣ
local notation "e₀" => ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))
local notation "e₁" => ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))
local notation "t" => M.t (ofAdd rankTwoFirst.val)

/-- The factor relating the sum of the two rank-two parameters to the unitary
coefficient at the first power diagonal. -/
def rankTwoScale (n : ℕ) (π : Fˣ) : ℂ :=
  q * (kpDiagonalHalfModulus F ((uniformizerDiagonal π rankTwoFirst.val) ^ n) : ℂ) / (q + 1)

theorem rankTwoScale_ne_zero (n : ℕ) (π : Fˣ) : rankTwoScale n π ≠ 0 := by
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (LocalField.residueCardinality_gt_one F)).ne'
  exact div_ne_zero (mul_ne_zero hq (kpDiagonalHalfModulus_ne_zero _)) (by norm_cast)

@[simp] theorem conj_rankTwoScale (n : ℕ) (π : Fˣ) : conj (rankTwoScale n π) = rankTwoScale n π := by
  simp [rankTwoScale]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma sum_action_fixed (U : Subgroup (K)) [U.Normal] [Fintype (K ⧸ U)]
    (hu : U ≤ M.cartanStabilizer rankTwoFirst) (x : V) (hk : x ∈ fixedVectors ρ M.κ.range) :
    ∑ k : K ⧸ U, ρ (M.κ k.out * t) x ∈ fixedVectors ρ M.κ.range := by
  rintro ⟨_, g, rfl⟩
  change ρ (M.κ g) _ = _
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ ?_
  intro k
  let l := ((QuotientGroup.mk g : K ⧸ U) * k).out
  let j := g * k.out
  have hj : j⁻¹ * l ∈ M.cartanStabilizer rankTwoFirst := by
    apply hu
    apply QuotientGroup.eq.mp
    rw [show j = g * k.out from rfl, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' _).symm
  have ha : Antitone (M.n • toAdd (ofAdd rankTwoFirst.val)) := fun i j hij =>
    nsmul_le_nsmul_right (rankTwoFirst.property.1 hij) _
  have he := M.t_inv_mul_κ_mul_t_of_antitone (ofAdd rankTwoFirst.val) ha ⟨(j⁻¹ * l).val, hj⟩
  change (t)⁻¹ * M.κ (j⁻¹ * l) * t = _ at he
  have hp := hk ⟨_, ⟨_, he.symm⟩⟩
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← map_mul]
  change ρ (M.κ j * t) x = ρ (M.κ l * t) x
  have hi : ρ ((t)⁻¹ * M.κ (j⁻¹ * l) * t) x = x := hp
  exact calc
    _ = ρ (M.κ j * t) (ρ ((t)⁻¹ * M.κ (j⁻¹ * l) * t) x) := congrArg _ hi.symm
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, map_mul M.κ j⁻¹ l, map_inv M.κ]; congr 2; group

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem rankTwo_cartanCoefficient (hr : M.HasSphericalRecursion)
    (ho : FML.ord F (M.ϖ : F) = 1) (hc : IsCompact (M.κ.range : Set E))
    (hop : IsOpen (M.κ.range : Set E)) (z : X) (hz : z (ofAdd 1) = M.χ M.tC)
    (b : InvariantPositiveForm ρ) (x : V) (hx : x ≠ 0) (hk : x ∈ fixedVectors ρ M.κ.range)
    (hl : ∀ y ∈ fixedVectors ρ M.κ.range, ∃ a : ℂ, y = a • x)
    (p : V →ₗ[ℂ] ℂ) (hp : p x ≠ 0)
    (hs : M.IsSemiSpherical (fun g => p (ρ g x)))
    (ht : ∀ a g, p (ρ (M.t a * g) x) = ((z * M.latticeModulus) a : ℂ) * p (ρ g x)) :
    kpUnitaryCoefficient b x (t) = rankTwoScale M.n M.ϖ * ((z e₀ : ℂ) + z e₁) := by
  let : Finite (K ⧸ M.cartanStabilizer rankTwoFirst) := M.finite_cartanQuotient _ hc hop
  let : (M.cartanStabilizer rankTwoFirst).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U := (M.cartanStabilizer rankTwoFirst).normalCore
  let := Fintype.ofFinite (K ⧸ U)
  have hu : U ≤ M.cartanStabilizer rankTwoFirst := Subgroup.normalCore_le _
  obtain ⟨a, ha⟩ := hl _ (M.sum_action_fixed U hu x hk)
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  have he (g : E) : p (ρ g x) = p x * M.sphericalVector (z * M.latticeModulus) g := by
    simpa only [map_one, Module.End.one_apply] using M.eq_mul_sphericalVector _ hω hs ht g
  have hv := congrArg p ha
  simp only [map_sum, he, ← Finset.mul_sum, map_smul, smul_eq_mul] at hv
  rw [mul_comm a] at hv
  have hm := M.rankTwo_cartanMean hr ho U hu z hz
  erw [mul_left_cancel₀ hp hv] at hm
  have hi (k : K) : b.rightFunctional x (ρ (M.κ k * t) x) = b.inner x (ρ (t) x) := by
    rw [b.rightFunctional_apply, map_mul, Module.End.mul_apply,
      ← b.invariant (M.κ k) x (ρ (t) x), show ρ (M.κ k) x = x from hk ⟨_, k, rfl⟩]
  have hy := congrArg (b.rightFunctional x) ha
  simp only [map_sum, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_smul,
    smul_eq_mul] at hy
  rw [b.rightFunctional_apply] at hy
  have hn : b.inner x x ≠ 0 := fun h => hx (b.definite _ h)
  have hq : q + 1 ≠ 0 := by norm_cast
  have hd : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ hd
  rw [kpUnitaryCoefficient, ← mul_div_assoc, hy, mul_div_cancel_right₀ _ hn]
  apply mul_left_cancel₀ hq
  rw [hm, rankTwoScale]
  change _ * _ * M.cartanFactor rankTwoFirst = _ * (_ * (q * M.cartanFactor rankTwoFirst / _ * _))
  field_simp

/-- Transfer the norm and determinant symmetry of a normalized coefficient to the
sum of the parameters by cancelling its real nonzero scale. -/
theorem rankTwoScale_bounds (n : ℕ) (π : Fˣ) {d s c : ℂ}
    (hc : c = rankTwoScale n π * s) (hb : ‖c‖ ≤ 1) (he : d * conj c = c) :
    ‖s‖ ≤ 1 / ‖rankTwoScale n π‖ ∧ d * conj s = s := by
  subst c
  rw [norm_mul, mul_comm] at hb
  rw [map_mul, conj_rankTwoScale, mul_left_comm] at he
  exact ⟨(le_div_iff₀ (norm_pos_iff.mpr (rankTwoScale_ne_zero n π))).mpr hb,
    mul_left_cancel₀ (rankTwoScale_ne_zero n π) he⟩

end Langlands.KazhdanPatterson.CoverSphericalModel
