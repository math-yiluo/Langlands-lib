import Langlands.Covering.KazhdanPatterson.KPSplitPowerFiber
import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation

/-! # The rank-two Weyl numerator and the normalized character sum -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa KTheory

attribute [local instance] trivialCoefficientAction

section Average

variable {F : Type*} [Field F] {n : ℕ} [NeZero n]

/-- The sum of a torus character and its Weyl conjugate in rank two. -/
def rankTwoWeylNumerator (α β : Fˣ →* ℂˣ) (d : Fin 2 → Fˣ) : ℂ :=
  (α (d 0) : ℂ) * (β (d 1) : ℂ) + (β (d 0) : ℂ) * (α (d 1) : ℂ)

open Classical in
private theorem root_average [Fintype (rootsOfUnity n F)] (hζ : (primitiveRoots n F).Nonempty)
    (α : Fˣ →* ℂˣ) (a : Fˣ) :
    (∑ z : rootsOfUnity n F, (α (z.val * a) : ℂ)) =
      if ∀ z : rootsOfUnity n F, α z.val = 1 then (n : ℂ) * (α a : ℂ) else 0 := by
  split
  · rename_i h
    obtain ⟨ζ, hζ⟩ := hζ
    have hc : Fintype.card (rootsOfUnity n F) = n := by
      rw [← Nat.card_eq_fintype_card]
      exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity
    simp [map_mul, h, hc]
  · rename_i h
    obtain ⟨w, hw⟩ := not_forall.mp h
    let f (z : rootsOfUnity n F) := (α (z.val * a) : ℂ)
    have he : (α w.val : ℂ) * (∑ z, f z) = ∑ z, f z := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft w) f]
      apply Finset.sum_congr rfl
      intro z _
      change _ = (α (w.val * z.val * a) : ℂ)
      rw [mul_assoc, map_mul, Units.val_mul]
    exact (mul_eq_zero.mp (show ((α w.val : ℂ) - 1) * (∑ z, f z) = 0 by
      rw [sub_mul, he, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr (fun he' => hw (Units.ext he')))

private theorem sum_pair {G : Type*} [Fintype G] (f g : G → ℂ) :
    (∑ z : Fin 2 → G, f (z 0) * g (z 1)) = (∑ a, f a) * (∑ b, g b) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv G).symm (fun z => f (z 0) * g (z 1)),
    Fintype.sum_prod_type, Fintype.sum_mul_sum]
  rfl

open Classical in
/-- The two Weyl terms survive together exactly when both inducing characters descend. -/
theorem rankTwoWeylNumerator_average (hζ : (primitiveRoots n F).Nonempty)
    (α β : Fˣ →* ℂˣ) (d : Fin 2 → Fˣ) :
    (∑ᶠ z : Fin 2 → rootsOfUnity n F, rankTwoWeylNumerator α β (fun i => (z i).val * d i)) =
      if (∀ z : rootsOfUnity n F, α z.val = 1) ∧ (∀ z : rootsOfUnity n F, β z.val = 1)
      then (n : ℂ) ^ 2 * rankTwoWeylNumerator α β d else 0 := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  let f (χ : Fˣ →* ℂˣ) (a : Fˣ) (z : rootsOfUnity n F) := (χ (z.val * a) : ℂ)
  rw [finsum_eq_sum_of_fintype]
  unfold rankTwoWeylNumerator
  rw [Finset.sum_add_distrib, sum_pair (f α (d 0)) (f β (d 1)),
    sum_pair (f β (d 0)) (f α (d 1))]
  unfold f
  simp only [root_average hζ]
  by_cases ha : ∀ z : rootsOfUnity n F, α z.val = 1 <;>
    by_cases hb : ∀ z : rootsOfUnity n F, β z.val = 1 <;>
      simp only [ha, hb, forall_const, ite_true, ite_false, true_and, false_and] <;> ring

end Average

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The factor left by the two root sums after normalization is the power index. -/
theorem rankTwo_lift_index (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty) :
    ((kpCharacterLiftConstant F 2 n 0)⁻¹ : ℂ) * (n : ℂ) ^ 2 =
      ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) := by
  have hd : kpCenterDegree 2 n 0 = 1 := by norm_num [kpCenterDegree, Int.gcd]
  have he : kpCharacterLiftConstant F 2 n 0 = LocalField.residueNormalizedAbsoluteValue F (n : F) := by
    norm_num [kpCharacterLiftConstant, hd, kpLocalDegreeFactor]
  obtain ⟨ζ, hζ⟩ := hζ
  have hc := ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity
  have hi : ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℝ) =
      (n : ℝ) * n / LocalField.residueNormalizedAbsoluteValue F (n : F) := by
    simpa only [hc] using (kpLocalUnitPowerIndex F n hn).2.2.2
  rw [he, ← Complex.ofReal_natCast (powMonoidHom n : Fˣ →* Fˣ).range.index, hi, div_eq_mul_inv]
  push_cast
  ring

omit [NeZero n] in
private theorem conj_fiber_sum {G : Type*} [Group G] (g x : G) (f : G → ℂ) :
    (∑ᶠ (t : G) (_ : t ^ n = (g⁻¹ * x * g) ^ n), f t) =
      ∑ᶠ (t : G) (_ : t ^ n = x ^ n), f (g⁻¹ * t * g) := by
  let e := MulAut.conj g⁻¹
  have he (t : G) : g⁻¹ * t * g = e t := by simp [e]
  rw [he x, ← finsum_comp_equiv e.toEquiv]
  change (∑ᶠ (t : G) (_ : e t ^ n = e x ^ n), f (e t)) = _
  simp only [← map_pow, e.injective.eq_iff, he]

open Classical in
/-- Evaluate the normalized lift sum for any weight with the specified Weyl formula
on the conjugated split torus. The formula is only required at regular powers. -/
theorem rankTwo_lift_sum_split (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (α β : Fˣ →* ℂˣ) (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ) (hd : Function.Injective (d ^ n))
    (f : GeneralLinear 2 F → ℂ)
    (hf : ∀ b : Fin 2 → Fˣ, b ^ n = d ^ n → f (g⁻¹ * diagonalUnits b * g) = rankTwoWeylNumerator α β b) :
    ((kpCharacterLiftConstant F 2 n 0)⁻¹ : ℂ) *
      (∑ᶠ (t : GeneralLinear 2 F) (_ : t ^ n = (g⁻¹ * diagonalUnits d * g) ^ n),
        f t * (ε.val (kpTwistedStarLiftRatio hn K H 0 (g⁻¹ * diagonalUnits d * g) t) : ℂ)) =
      if (∀ z : rootsOfUnity n F, α z.val = 1) ∧ (∀ z : rootsOfUnity n F, β z.val = 1)
      then ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) * rankTwoWeylNumerator α β d else 0 := by
  have hA : ∀ a : rootsOfUnity n F, a ^ n = 1 := fun a => Subtype.ext a.property
  rw [conj_fiber_sum, kpSplit_finsum_power_fiber d hd]
  have he (b : Fin 2 → Fˣ) (hb : b ^ n = d ^ n) :
      f (g⁻¹ * diagonalUnits b * g) * (ε.val (kpTwistedStarLiftRatio hn K H 0
        (g⁻¹ * diagonalUnits d * g) (g⁻¹ * diagonalUnits b * g)) : ℂ) = rankTwoWeylNumerator α β b := by
    have hb' : Function.Injective (b ^ n) := hb.symm ▸ hd
    have hratio : kpTwistedStarLiftRatio hn K H 0 (g⁻¹ * diagonalUnits d * g)
        (g⁻¹ * diagonalUnits b * g) = 1 := by
      rw [kpTwistedStarLiftRatio, kpTwistedStarMap_conj, kpTwistedStarMap_conj,
        kpTwistedStarMap_diagonalUnits hn hζ hA K H 0 hH hK d hd,
        kpTwistedStarMap_diagonalUnits hn hζ hA K H 0 hH hK b hb', hb, mul_inv_cancel]
      rfl
    rw [hratio, map_one, Units.val_one, mul_one, hf b hb]
  simp only [fun z => he _ (kpSplitRoot_pow d z)]
  rw [rankTwoWeylNumerator_average hζ]
  split
  · rw [← mul_assoc, rankTwo_lift_index hn hζ]
  · rw [mul_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- At a nonsplit power a weight supported on split classes contributes nothing,
independently of the star ratio. -/
theorem rankTwo_lift_sum_nonsplit (x : GeneralLinear 2 F)
    (hx : ¬∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g)
    (f w : GeneralLinear 2 F → ℂ) (hf : ∀ t, f t ≠ 0 →
      ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), t = g⁻¹ * diagonalUnits d * g) :
    (∑ᶠ (t : GeneralLinear 2 F) (_ : t ^ n = x ^ n), f t * w t) = 0 := by
  rw [← finsum_subtype_eq_finsum_cond]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨t, ht⟩
  suffices f t = 0 from mul_eq_zero_of_left this _
  by_contra h
  obtain ⟨g, d, rfl⟩ := hf t h
  apply hx
  refine ⟨g, d ^ n, ?_⟩
  rw [← ht, map_pow]
  simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := diagonalUnits d) (i := n))

end Langlands.KazhdanPatterson
