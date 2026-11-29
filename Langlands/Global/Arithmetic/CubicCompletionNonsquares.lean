import Langlands.Global.Arithmetic.TotallyComplexQuadraticDisjoint
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Quadratic radicands remaining nonsquare in the completions of a cubic field -/

noncomputable section

universe u

open NumberField IsDedekindDomain Polynomial
open Langlands.ClassFieldTheory.Global
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Global

open AdelicFunctoriality

variable {F B : Type u} [Field F] [NumberField F] [Field B] [NumberField B] [Algebra F B]

private theorem exists_sub_sq_ne (K : Type u) [Field K] [Finite K] :
    ∃ c : K, ∀ x : K, x - x ^ 2 ≠ c := by
  have h : ¬ Function.Injective (fun x : K => x - x ^ 2) := fun hi =>
    zero_ne_one (hi (by simp))
  have hn : ¬ Function.Surjective (fun x : K => x - x ^ 2) :=
    fun hs => h (Finite.injective_iff_surjective.mpr hs)
  change ¬ ∀ y : K, ∃ x : K, x - x ^ 2 = y at hn
  push Not at hn
  exact hn

private theorem residue_degree_one_of_exists_even_ramification
    (v : FinitePlace F) (hdeg : Module.finrank F B = 3)
    (hw₀ : ∃ w₀ : FinitePlacesAbove B v, Even (w₀.val.asIdeal.ramificationIdx (𝓞 F))) :
    ∀ w : FinitePlacesAbove B v, w.val.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  classical
  let e (w : FinitePlacesAbove B v) := w.val.asIdeal.ramificationIdx (𝓞 F)
  let f (w : FinitePlacesAbove B v) := w.val.asIdeal.inertiaDeg (𝓞 F)
  have he (w : FinitePlacesAbove B v) : 0 < e w := Ideal.ramificationIdx_pos (𝓞 F) w.val.asIdeal
  have hf (w : FinitePlacesAbove B v) : 0 < f w := Ideal.inertiaDeg_pos w.val.asIdeal (𝓞 F)
  have hsum : (∑ w, e w * f w) = 3 := (finitePlacesAbove_sum_ramification_inertia v).trans hdeg
  have hbound (w : FinitePlacesAbove B v) : e w * f w ≤ 3 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun w => e w * f w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  obtain ⟨w₀, k, hk⟩ := hw₀
  change e w₀ = k + k at hk
  have h₀ := hbound w₀
  have he₀ : e w₀ = 2 := by
    have : e w₀ ≤ e w₀ * f w₀ := Nat.le_mul_of_pos_right _ (hf w₀)
    have := he w₀
    omega
  have hf₀ : f w₀ = 1 := by
    rw [he₀] at h₀
    have := hf w₀
    omega
  intro w
  change f w = 1
  by_cases hw : w = w₀
  · exact hw ▸ hf₀
  · have ht : e w * f w + e w₀ * f w₀ ≤ 3 := by
      rw [← hsum, ← Finset.sum_pair (f := fun w => e w * f w) hw]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    rw [he₀, hf₀] at ht
    have h := Nat.le_mul_of_pos_left (f w) (he w)
    have := hf w
    omega

private theorem exists_nonsquare_open_of_residue_degree_one (v : FinitePlace F)
    (hdeg : ∀ w : FinitePlacesAbove B v, w.val.asIdeal.inertiaDeg (𝓞 F) = 1) :
    ∃ U : Set (FiniteCompletion F v), IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, ∀ w : FinitePlacesAbove B v, ∀ x : FiniteCompletion B w.val,
        x ^ 2 ≠ FiniteExtension.completionMap v w.val a := by
  let K := FiniteCompletion F v
  let R := v.adicCompletionIntegers F
  let k := IsLocalRing.ResidueField R
  obtain ⟨c₀, hc₀⟩ := exists_sub_sq_ne k
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (R := R) c₀
  let U := (fun a : K => (1 - a) / 4) ⁻¹' Metric.ball (c : K) 1
  have ha₀ : (1 - 4 * (c : K)) ∈ U := by
    change (1 - (1 - 4 * (c : K))) / 4 ∈ Metric.ball (c : K) 1
    let : CharZero (v.adicCompletion F) := Algebra.charZero_of_charZero F _
    have h4 : (4 : v.adicCompletion F) ≠ 0 := by norm_num
    rw [show (1 - (1 - 4 * (c : K))) / 4 = (c : K) by
      rw [sub_sub_cancel, mul_comm, mul_div_cancel_right₀ _ h4]]
    exact Metric.mem_ball_self zero_lt_one
  refine ⟨U, Metric.isOpen_ball.preimage ((continuous_const.sub continuous_id).div_const 4),
    ⟨_, ha₀⟩, ?_⟩
  intro a ha w x hx
  let b : K := (1 - a) / 4
  have hb : ‖b - (c : K)‖ < 1 := by
    have h := Metric.mem_ball.mp (show b ∈ Metric.ball (c : K) 1 from ha)
    rwa [dist_eq_norm] at h
  have hcint : ‖(c : K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr c.property
  have hbint : ‖b‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (b - (c : K)) (c : K)
    rw [sub_add_cancel] at h
    exact h.trans (max_le hb.le hcint)
  let bR : R := ⟨b, Valued.toNormedField.norm_le_one_iff.mp hbint⟩
  have hbar : IsLocalRing.residue R bR = c₀ := by
    rw [← hc]
    apply sub_eq_zero.mp
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))) (a := bR - c)).mpr
    exact Valued.toNormedField.norm_lt_one_iff.mp hb
  let M := FiniteCompletion B w.val
  let S := w.val.adicCompletionIntegers B
  let m := IsLocalRing.ResidueField S
  let f := FiniteExtension.completionMap v w.val
  let z : M := (1 - x) / 2
  have hz : z - z ^ 2 = f b := by
    dsimp only [z, b]
    rw [map_div₀, map_sub, map_one, map_ofNat, ← hx]
    field_simp
    ring
  let bS : S := FiniteExtension.completionIntegersMap v w.val bR
  have hbS : (algebraMap S M) bS = f b := rfl
  let p : S[X] := X ^ 2 + (-X + C bS)
  have hp : p.Monic := by
    apply (monic_X_pow 2).add_of_left
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by decide)))
  have hpz : aeval z p = 0 := by
    simp only [p, map_add, map_pow, aeval_X, map_neg, aeval_C, hbS, ← hz]
    ring
  have hint : IsIntegral S z := ⟨p, hp, hpz⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hys : y - y ^ 2 = bS := by
    apply (FaithfulSMul.algebraMap_injective S M)
    simpa only [map_sub, map_pow, hy, hbS] using hz
  have hfin : Module.finrank k m = 1 := by
    have h := Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal S)
    exact h.symm.trans ((FiniteExtension.completionIntegers_inertiaDeg v w.val).trans (hdeg w))
  let j := algebraMap k m
  obtain ⟨d, hd⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin).2 (IsLocalRing.residue S y)
  have hbr : IsLocalRing.residue S bS = j c₀ := by
    rw [← hbar]
    rfl
  apply hc₀ d
  apply j.injective
  rw [map_sub, map_pow, hd, ← hbr, ← map_pow, ← map_sub, hys]

/-- At each place of the ground field a nonempty open set of radicands
remains nonsquare in every completion of the cubic field above it. -/
theorem exists_cubicCompletion_nonsquare_open (v : FinitePlace F) (hdeg : Module.finrank F B = 3) :
    ∃ U : Set (FiniteCompletion F v), IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, ∀ w : FinitePlacesAbove B v, ∀ x : FiniteCompletion B w.val,
        x ^ 2 ≠ FiniteExtension.completionMap v w.val a := by
  by_cases he : ∃ w : FinitePlacesAbove B v, Even (w.val.asIdeal.ramificationIdx (𝓞 F))
  · exact exists_nonsquare_open_of_residue_degree_one v
      (residue_degree_one_of_exists_even_ramification v hdeg he)
  · push Not at he
    obtain ⟨π, hπ⟩ := exists_unitsExponent_eq_neg_one v
    let U := Metric.ball (π : FiniteCompletion F v) ‖(π : FiniteCompletion F v)‖
    refine ⟨U, Metric.isOpen_ball, ⟨π, Metric.mem_ball_self (norm_pos_iff.mpr π.ne_zero)⟩, ?_⟩
    intro a ha w x
    let e := w.val.asIdeal.ramificationIdx (𝓞 F)
    have hv : Valued.v (FiniteExtension.completionMap v w.val a) = WithZero.exp (-(e : ℤ)) := by
      rw [FiniteExtension.valuation_completionMap, valuation_eq_on_uniformizer_ball v π a ha,
        valued_units, hπ, ← WithZero.exp_nsmul]
      congr 1
      simp [e]
    have hodd : Odd (-(e : ℤ)) := by
      obtain ⟨m, hm⟩ : Odd e := Nat.not_even_iff_odd.mp (he w)
      exact ⟨-(m : ℤ) - 1, by omega⟩
    exact sq_ne_of_odd_valuation w.val hv hodd

end Langlands.Global
