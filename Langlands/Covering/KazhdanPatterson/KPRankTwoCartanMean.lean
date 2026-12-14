import Langlands.Covering.KazhdanPatterson.KPSphericalRecursionCriterion

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.IntegralReduction GeneralLinear.PositiveSpherical
open Conductor Multiplicative Filter _root_.Topology

/-- The first dominant coweight in rank two. -/
def rankTwoFirst : SphericalDominantExponents 1 :=
  ⟨Pi.single 0 1, by decide, by decide⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E C : Type} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)
    (hr : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)

local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O 1
local notation "R" => LocalField.ResidueField F
local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "red" => reduction O 1
local notation "X" => Multiplicative (Fin 2 → ℤ) →* ℂˣ
local notation "e₀" => ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))
local notation "e₁" => ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))
local notation "sw" => Equiv.swap (0 : Fin 2) 1

variable (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer 1)) [U.FiniteIndex] [U.Normal] (hu : U ≤ M.cartanStabilizer rankTwoFirst)

omit [U.Normal] in
include ho in
private theorem first_id (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    M.permAverage rankTwoFirst U z 1 = (z e₀ : ℂ) := by
  have he : integralPerm v (1 : Equiv.Perm (Fin 2)) = 1 := Subtype.ext (map_one (permutation _ _))
  rw [permAverage, he, M.congruenceAverage_one_mul_modulus ho rankTwoFirst z hz]
  rfl

include hr ho hu in
private theorem first_swap_regular (z : X) (hz : z (ofAdd 1) = M.χ M.tC)
    (hne : z (latticeRoot 0 1) ≠ 1) :
    M.permAverage rankTwoFirst U z sw = q * (z e₁ : ℂ) := by
  have h := hr rankTwoFirst U hu 0 1 rfl 1 (by decide) z hz
  have hswap : latticeSwap 0 1 e₀ = e₁ := by
    apply toAdd.injective
    funext i
    fin_cases i <;> simp [latticeSwap]
  rw [mul_one, simpleReflection, M.first_id ho U z hz,
    M.first_id ho U _ (show (z.comp (latticeSwap 0 1)) (ofAdd 1) = M.χ M.tC from hz),
    MonoidHom.comp_apply, hswap] at h
  have hroot : latticeRoot (0 : Fin 2) 1 * e₁ = e₀ := by
    apply toAdd.injective
    funext i
    fin_cases i <;> simp [latticeRoot]
  have he : (z (latticeRoot 0 1) : ℂ) * (z e₁ : ℂ) = (z e₀ : ℂ) := by
    rw [← Units.val_mul, ← map_mul, hroot]
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (by exact (Nat.zero_lt_of_lt
    (LocalField.residueCardinality_gt_one F)).ne')
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hq) (sub_ne_zero.mpr
    (show (1 : ℂ) ≠ z (latticeRoot 0 1) from fun e => hne (Units.ext e.symm))))
  rw [eq_sub_iff_add_eq.mpr h, ← he]
  field_simp
  ring

include hr ho hu in
private theorem first_swap (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    M.permAverage rankTwoFirst U z sw = q * (z e₁ : ℂ) := by
  by_cases hx : z (latticeRoot 0 1) = 1
  · have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), M.permAverage rankTwoFirst U (z * rootPerturb 0 1 t) sw =
        q * ((z * rootPerturb (m := 1) 0 1 t : X) e₁ : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply M.first_swap_regular hr ho U hu
      · rw [MonoidHom.mul_apply, rootPerturb_scalar, mul_one, hz]
      · rw [MonoidHom.mul_apply, hx, one_mul]
        exact rootPerturb_ne (by decide) ht
    have hc : Continuous (fun t : ℝ => q * ((z * rootPerturb (m := 1) 0 1 t : X) e₁ : ℂ)) := by
      simp only [MonoidHom.mul_apply, Units.val_mul, rootPerturb, MonoidHom.coe_mk,
        OneHom.coe_mk, Units.val_mk0]
      fun_prop
    have hl := tendsto_nhds_unique_of_eventuallyEq
      ((M.continuous_permAverage rankTwoFirst U z sw 0 1).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto (hc.continuousWithinAt (x := 0)).tendsto he
    rw [rootPerturb_zero, mul_one z] at hl
    exact hl
  exact M.first_swap_regular hr ho U hu z hz hx

private theorem bottom_nonzero {k : Type} [Field k] (g : GeneralLinear 2 k)
    (h : g 1 0 = 0) : g 1 1 ≠ 0 := by
  intro h'
  have he : (g * g⁻¹).val 1 1 = 1 := by rw [mul_inv_cancel]; simp
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h, h'] at he; simp at he

private theorem lower_nonzero {k : Type} [Field k] (g : GeneralLinear 2 k)
    (h : g 0 1 = 0) : g 1 1 ≠ 0 := by
  intro h'
  have he : (g⁻¹ * g).val 1 1 = 1 := by rw [inv_mul_cancel]; simp
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h, h'] at he; simp at he

open scoped Classical in
include hr ho hu in
theorem rankTwo_congruenceAverage (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (k : K) :
    M.congruenceAverage rankTwoFirst (z * M.latticeModulus) U k =
      if red k 1 1 = 0 then q * (z e₁ : ℂ) else (z e₀ : ℂ) := by
  obtain ⟨a, ha, w, l, hl, hk⟩ := exists_upper_perm_lower (red k)
  have hupp : (lift O 1 a).val ∈ upperUnipotent 2 F := by
    rw [mem_upperUnipotent_iff] at ha ⊢
    exact ⟨fun i j h => by simp [ha.1 i j h], fun i => by simp [ha.2 i]⟩
  have hlow : ∀ i j, i < j → (lift O 1 l).val i j = 0 := by
    intro i j h
    simp [hl i j h]
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  have hred : red k = red (lift O 1 a * integralPerm v w * lift O 1 l) := by simp [hk]
  rw [M.congruenceAverage_perm rankTwoFirst _ hω U hu hupp hlow hred, hk]
  have ha0 := ((mem_upperUnipotent_iff _ _ _).mp ha).1 1 0 (by decide)
  have ha1 := ((mem_upperUnipotent_iff _ _ _).mp ha).2 1
  have hl0 := hl 0 1 (by decide)
  have hw : w = 1 ∨ w = sw := (by decide : ∀ u : Equiv.Perm (Fin 2), u = 1 ∨ u = sw) w
  rcases hw with rfl | rfl
  · rw [ite_eq_right]
    · exact M.first_id ho U z hz
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1] using lower_nonzero l hl0
  · rw [ite_eq_left]
    · exact M.first_swap hr ho U hu z hz
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, hl0]

open scoped Classical

private lemma sum_row {k : Type} [Field k] [Fintype k] (g : GeneralLinear 2 k) (x y : ℂ) :
    (if g 1 0 = 0 then y else x) + (∑ a : k, if g 1 0 * a + g 1 1 = 0 then y else x) =
      (Fintype.card k : ℂ) * x + y := by
  by_cases hc : g 1 0 = 0
  · simp [hc, bottom_nonzero g hc, add_comm]
  have he (a : k) : (if g 1 0 * a + g 1 1 = 0 then y else x) =
      x + if a = -g 1 1 / g 1 0 then y - x else 0 := by
    rw [add_eq_zero_iff_eq_neg, mul_comm, ← eq_div_iff hc]
    split <;> ring
  simp only [he, ite_eq_right hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

local notation "T" => fun a : R => lift O 1 (transvectionUnit (m := 1) 0 1 (by decide) a)
local notation "S" => integralPerm v sw

include hr ho hu in
private lemma row_average [Fintype R] (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (k : K) :
    let f := M.congruenceAverage rankTwoFirst (z * M.latticeModulus) U
    f (k * S) + (∑ a : R, f (k * (T) a)) = q * ((z e₀ : ℂ) + z e₁) := by
  have hs : red (k * S) 1 1 = red k 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have ht (a : R) : red (k * (T) a) 1 1 = red k 1 0 * a + red k 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, transvectionUnit_val, Matrix.transvection,
      Matrix.single_apply, Matrix.one_apply]
  dsimp only
  simp only [M.rankTwo_congruenceAverage hr ho U hu z hz, hs, ht]
  rw [sum_row, LocalField.residueCardinality, Nat.card_eq_fintype_card, mul_add]


include hu in
private lemma sum_shift [Fintype (K ⧸ U)] (ω : X) (hω : ω (ofAdd 1) = M.χ M.tC) (g : K) :
    (∑ k : K ⧸ U, M.congruenceAverage rankTwoFirst ω U (k.out * g)) =
      ∑ k : K ⧸ U, M.congruenceAverage rankTwoFirst ω U k.out := by
  refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g)) _ _ ?_
  intro k
  apply sphericalFiniteAverage.congr
  intro p _
  apply M.cartanValue_eq rankTwoFirst ω hω
  apply hu
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  rfl

include hr ho hu in
theorem rankTwo_cartanMean [Fintype (K ⧸ U)] (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    (q + 1) * (∑ k : K ⧸ U, M.sphericalVector (z * M.latticeModulus) (M.κ k.out * M.t e₀)) =
      (Fintype.card (K ⧸ U) : ℂ) * (q * ((z e₀ : ℂ) + z e₁)) * M.cartanFactor rankTwoFirst := by
  let := Fintype.ofFinite R
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (K ⧸ U)) = Finset.univ)
    (fun k _ => M.row_average hr ho U hu z hz k.out)
  dsimp only at he
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset R))] at he
  simp only [M.sum_shift U hu _ hω, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [← one_add_mul, add_comm, ← Nat.card_eq_fintype_card] at he
  have hv := (M.sum_cartanIntegrand rankTwoFirst _ hω U hu
    (sphericalFiniteAverage (red).ker U) (sphericalFiniteAverage.one _ _)).trans
    (M.sum_cartanIntegrand rankTwoFirst _ hω U hu (LinearMap.proj 1) rfl).symm
  unfold congruenceAverage at he
  rw [hv] at he
  simp only [LinearMap.proj_apply, cartanIntegrand, one_mul, ← Finset.sum_div, ← mul_div_assoc] at he
  exact (div_eq_iff (M.cartanFactor_ne_zero rankTwoFirst)).mp he

end Langlands.KazhdanPatterson.CoverSphericalModel
