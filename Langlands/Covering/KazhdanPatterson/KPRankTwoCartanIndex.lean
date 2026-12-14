import Langlands.Covering.KazhdanPatterson.KPRankTwoCartanMean

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.IntegralReduction GeneralLinear.PositiveSpherical
open GeneralLinear.TorusConjugateIntegral GeneralLinear.CartanQuotient Conductor

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : Fˣ} (hπ : IsUniformizingElement (ValuativeRel.valuation F) π)

local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O 1
local notation "R" => LocalField.ResidueField F
local notation "q" => LocalField.residueCardinality F
local notation "red" => reduction O 1
local notation "H" => (conjIntegral v π rankTwoFirst.val).subgroupOf K
local notation "T" => fun a : R => lift O 1 (transvectionUnit (m := 1) 0 1 (by decide) a)
local notation "S" => integralPerm v (Equiv.swap (0 : Fin 2) 1)

/-- Integral representatives of the first Cartan quotient at exponent one.
The extra point is represented by the nontrivial Weyl element. -/
def rankTwoNeighbor (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Option (LocalField.ResidueField F)) :
    integralSubgroup (ValuativeRel.valuation F).integer 1 :=
  a.elim (integralPerm (ValuativeRel.valuation F) (Equiv.swap (0 : Fin 2) 1))
    (fun t => lift (ValuativeRel.valuation F).integer 1 (transvectionUnit (m := 1) 0 1 (by decide) t))

include hπ in
private theorem mem_first (k : K) : k ∈ H ↔ red k 0 1 = 0 := by
  have hz : red k 0 1 = 0 ↔ v (k.val 0 1) < 1 := by
    have he (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ v (x : F) < 1 := (v).mem_maximalIdeal_iff
    rw [reduction_apply, IsLocalRing.residue_eq_zero_iff, he,
      integralEquiv_symm_apply_val]
  rw [Subgroup.mem_subgroupOf, mem_conjIntegral_iff_le _ _ k.property, hz]
  have he := lt_pow_iff hπ (k.val 0 1) 0
  rw [zpow_zero] at he
  rw [he]
  constructor
  · intro h
    simpa [rankTwoFirst] using h 0 1
  · intro h i j
    have hb := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp k.property).1 i j)
    fin_cases i <;> fin_cases j
    · simpa using hb
    · simpa [rankTwoFirst] using h
    · exact hb.trans (by simpa [rankTwoFirst] using
        (zpow_right_strictAnti₀ (valuation_pos v π) hπ.1).antitone (by decide : (-1 : ℤ) ≤ 0))
    · simpa using hb

include hπ in
private theorem first_index : (H).index = q + 1 := by
  let r := rankTwoNeighbor F
  let f : Option R → K ⧸ H := fun a => QuotientGroup.mk (r a)
  have hs : (S)⁻¹ = S := by
    apply Subtype.ext
    change (permutation 2 F _)⁻¹ = _
    rw [← map_inv, Equiv.swap_inv]
    rfl
  have he (k : K) : f none = QuotientGroup.mk k ↔ red k 1 1 = 0 := by
    change (QuotientGroup.mk S : K ⧸ H) = _ ↔ _
    rw [QuotientGroup.eq, mem_first hπ, hs]
    simp [Matrix.mul_apply]
  have ht (a : R) (k : K) : f (some a) = QuotientGroup.mk k ↔ red k 0 1 = a * red k 1 1 := by
    change (QuotientGroup.mk ((T) a) : K ⧸ H) = _ ↔ _
    rw [QuotientGroup.eq, mem_first hπ]
    simp [transvectionUnit_inv, Matrix.mul_apply, Fin.sum_univ_two, transvectionUnit_val,
      Matrix.transvection, Matrix.single_apply, Matrix.one_apply, ← sub_eq_add_neg, sub_eq_zero]
  have hi : Function.Injective f := by
    rintro (_|a) (_|b) h
    · rfl
    · have := (he ((T) b)).mp h
      simp [transvectionUnit_val, Matrix.transvection] at this
    · have := (he ((T) a)).mp h.symm
      simp [transvectionUnit_val, Matrix.transvection] at this
    · have := (ht a ((T) b)).mp h
      simpa [transvectionUnit_val, Matrix.transvection, Matrix.single_apply, Matrix.one_apply] using
        congrArg some this.symm
  have hsur : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ k =>
      by_cases h : red k 1 1 = 0
      · exact ⟨none, (he k).mpr h⟩
      · exact ⟨some (red k 0 1 / red k 1 1), (ht _ _).mpr (div_mul_cancel₀ _ h).symm⟩
  let := Fintype.ofFinite R
  refine (Nat.card_congr (Equiv.ofBijective f ⟨hi, hsur⟩).symm).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rfl

variable {E C : Type} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)

theorem rankTwoFirst_degree : degree rankTwoFirst.val = 1 := by decide

/-- The number of right translates of the lifted integral group in the first power coset. -/
theorem rankTwo_cartanIndex : (M.cartanStabilizer rankTwoFirst).index = q ^ M.n.pred * (q + 1) := by
  let H₁ := (conjIntegral v M.ϖ rankTwoFirst.val).subgroupOf K
  have hle : M.cartanStabilizer rankTwoFirst ≤ H₁ := by
    unfold cartanStabilizer
    rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero M.n_ne_zero), succ_nsmul,
      add_comm (M.n.pred • rankTwoFirst.val) rankTwoFirst.val]
    exact fun _ h => conjIntegral_add_le M.hϖ rankTwoFirst.property.1
      (show Antitone (M.n.pred • rankTwoFirst.val) from fun _ _ hle =>
        nsmul_le_nsmul_right (rankTwoFirst.property.1 hle) _) h
  rw [← Subgroup.relIndex_mul_index hle, first_index M.hϖ]
  unfold cartanStabilizer H₁
  rw [Subgroup.relIndex_subgroupOf (show conjIntegral v M.ϖ rankTwoFirst.val ≤ K from inf_le_left)]
  have he := relIndex_succ_smul M.hϖ rankTwoFirst.property.1 M.n.pred
  rw [show M.n.pred + 1 = M.n from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero M.n_ne_zero), rankTwoFirst_degree] at he
  rw [he, Int.toNat_one, mul_one]
  rfl

open Multiplicative
variable [TopologicalSpace E] [IsTopologicalGroup E]
local notation "X" => Multiplicative (Fin 2 → ℤ) →* ℂˣ
local notation "e₀" => ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))
local notation "e₁" => ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))

/-- The normalized first Cartan sum is the trace of the two power parameters. -/
theorem rankTwo_cartanSum (hr : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (hc : IsCompact (M.κ.range : Set E)) (hop : IsOpen (M.κ.range : Set E))
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    M.cartanFactor rankTwoFirst * M.cartanSum rankTwoFirst (z * M.latticeModulus) =
      (z e₀ : ℂ) + z e₁ := by
  let J := M.cartanStabilizer rankTwoFirst
  let : Finite (K ⧸ J) := M.finite_cartanQuotient _ hc hop
  let : J.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U := J.normalCore
  let := Fintype.ofFinite (K ⧸ U)
  have hu : U ≤ M.cartanStabilizer rankTwoFirst := Subgroup.normalCore_le _
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  have hs := M.sum_sphericalVector_cartan rankTwoFirst _ hω U hu 1
  simp only [one_mul] at hs
  have hm := M.rankTwo_cartanMean hr ho U hu z hz
  erw [hs] at hm
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex_mul_index hu,
    M.rankTwo_cartanIndex, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hm
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt
    (LocalField.residueCardinality_gt_one F)).ne'
  have hr' : (U.relIndex (M.cartanStabilizer rankTwoFirst) : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro h
    have he := Subgroup.relIndex_mul_index hu
    rw [h, zero_mul] at he
    exact U.index_ne_zero_of_finite he.symm
  have hq' : (q : ℂ) + 1 ≠ 0 := by norm_cast
  have hf := M.cartanFactor_sq rankTwoFirst ho
  rw [rankTwoFirst_degree, Int.toNat_one, mul_one] at hf
  apply mul_left_cancel₀ (mul_ne_zero hq' hr')
  rw [show (q : ℂ) ^ M.n = (q : ℂ) ^ M.n.pred * q by
    rw [← pow_succ, show M.n.pred + 1 = M.n from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero M.n_ne_zero)]] at hf
  linear_combination (M.cartanFactor rankTwoFirst) * hm +
    ((q : ℂ) + 1) * (U.relIndex (M.cartanStabilizer rankTwoFirst) : ℂ) *
    ((z e₀ : ℂ) + z e₁) *
    (eq_div_iff (mul_ne_zero (pow_ne_zero M.n.pred hq) hq) |>.mp (hf.trans (one_div _).symm))

end Langlands.KazhdanPatterson.CoverSphericalModel
