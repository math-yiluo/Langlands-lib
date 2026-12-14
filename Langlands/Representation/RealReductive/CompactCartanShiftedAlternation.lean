import Langlands.Representation.RealReductive.CompactCartanWeylRootReflection
import Mathlib.Algebra.MonoidAlgebra.Support

/-! # Shifted alternation and the compact Weyl orbit -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open AddMonoidAlgebra
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "W" => R.compactWeylGroup 𝔱
local notation "C" => R.compactPositiveRoots Δ
local notation "r" => rho C
local notation "act" => R.compactWeylOnWeights h𝔱

/-- The compact Weyl action shifted by the compact half sum. -/
def compactShiftedWeyl (Δ : Set V) (s : W) (μ : V) : V :=
  act s (μ + rho (R.compactPositiveRoots Δ)) - rho (R.compactPositiveRoots Δ)

local notation "shift" => R.compactShiftedWeyl h𝔱 Δ

@[simp] theorem compactShiftedWeyl_one (μ : V) : shift 1 μ = μ := by
  rw [compactShiftedWeyl, map_one, Module.End.one_apply, add_sub_cancel_right]

theorem compactShiftedWeyl_mul (s u : W) (μ : V) : shift (s * u) μ = shift s (shift u μ) := by
  simp only [compactShiftedWeyl, sub_add_cancel, map_mul, Module.End.mul_apply]

variable [ConnectedSpace G]

include hΔ in
private theorem compactShiftedWeyl_stabilizer {ν : V}
    (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) (s : W) (he : shift s ν = ν) :
    s = 1 := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨L, hL, hsum, hnil⟩ := R.exists_compactWeylDifference_connected h𝔱 hΔ hν n
  rw [compactShiftedWeyl, sub_eq_iff_eq_add, R.compactWeylOnWeights_mk_apply] at he
  rw [he] at hsum
  have hz : L.sum = 0 := add_left_cancel (hsum.symm.trans (add_zero _).symm)
  apply hnil
  obtain ⟨X, _, hx⟩ := hΔ
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hp (T : List V) (ht : ∀ α ∈ T, α ∈ C) : 0 ≤ p T.sum := by
    induction T with
    | nil => simp
    | cons a T ih =>
      rw [List.sum_cons, map_add]
      have ha : 0 < p a := (hx ▸ (ht a (List.mem_cons_self ..)).1).2
      exact add_nonneg ha.le (ih fun b hb => ht b (List.mem_cons_of_mem _ hb))
  cases L with
  | nil => rfl
  | cons a T =>
    have ha : 0 < p a := (hx ▸ (hL a (List.mem_cons_self ..)).1).2
    have ht := hp T (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    have hh := congrArg p hz
    rw [List.sum_cons, map_add, map_zero] at hh
    exact ((add_pos_of_pos_of_nonneg ha ht).ne' hh).elim

include hΔ in
theorem compactShiftedWeyl_injective {ν : V} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) :
    Function.Injective (fun s => shift s ν) := by
  intro s u he
  change shift s ν = shift u ν at he
  apply inv_mul_eq_one.mp
  apply R.compactShiftedWeyl_stabilizer h𝔱 hΔ hν
  rw [R.compactShiftedWeyl_mul, ← he, ← R.compactShiftedWeyl_mul, inv_mul_cancel,
    R.compactShiftedWeyl_one]

variable (c : (𝔱 →ₗ[ℝ] ℂ) → ℂ)
  (hint : ∀ μ, c μ ≠ 0 → R.IsAnalyticallyIntegral 𝔱 μ)
  (halt : ∀ α, IsSimpleRoot (R.compactPositiveRoots Δ) α → ∀ μ,
    c (R.compactCartanReflectWeight α (μ + rho (R.compactPositiveRoots Δ)) -
      rho (R.compactPositiveRoots Δ)) = -c μ)

include hΔ halt in
/-- Shifted simple alternation implies the full determinant transformation law. -/
theorem compactShiftedWeyl_alternating {μ : V} (hi : R.IsAnalyticallyIntegral 𝔱 μ) (s : W) :
    c (shift s μ) = (R.compactWeylSign h𝔱 s : ℂ) * c μ := by
  refine R.compactWeyl_induction h𝔱 hΔ (fun u => c (shift u μ) =
    (R.compactWeylSign h𝔱 u : ℂ) * c μ) (by simp) ?_ s
  intro u α ha ih
  have him (X : 𝔱) : (act u (μ + r) X).re = 0 := by
    let Y := R.compactWeylOnCartan h𝔱 u⁻¹ X
    have h := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ) Y
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re] at h
    change ((μ + r) Y).re = 0
    rw [LinearMap.add_apply, Complex.add_re, R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hi Y]
    linarith
  have he : shift (R.compactReflectionClass h𝔱 ha.1.2 * u) μ =
      R.compactCartanReflectWeight α (shift u μ + r) - r := by
    unfold compactShiftedWeyl
    rw [map_mul, Module.End.mul_apply, R.compactWeylOnWeights_reflection h𝔱 _ him, sub_add_cancel]
  rw [he, halt α ha, map_mul, R.compactWeylSign_reflection, neg_one_mul, Int.cast_neg,
    neg_mul, neg_inj] at ih
  exact ih

include hΔ halt hint in
/-- Every nonzero coefficient can be moved to a dominant integral weight. -/
theorem compactShiftedWeyl_exists_dominant {μ : V} (hn : c μ ≠ 0) :
    ∃ s : W, c (shift s μ) ≠ 0 ∧ R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (shift s μ) := by
  classical
  have : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let := Fintype.ofFinite W
  obtain ⟨X, _, hx⟩ := id hΔ
  let p : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  obtain ⟨s, _, hmax⟩ := Finset.univ.exists_max_image (fun u => p (shift u μ)) Finset.univ_nonempty
  let ν := shift s μ
  have hn' : c ν ≠ 0 := by
    unfold ν
    rw [R.compactShiftedWeyl_alternating h𝔱 hΔ c halt (hint μ hn)]
    exact mul_ne_zero (Int.cast_ne_zero.mpr ((Group.isUnit s).map (R.compactWeylSign h𝔱)).ne_zero) hn
  have hi := hint ν hn'
  refine ⟨s, hn', R.isDominant_compactPositiveRoots_of_simple h𝔱 hΔ ?_, hi⟩
  intro α ha
  let f := R.compactCartanCorootEvaluation α
  have hp : 0 < f (ν + r) := by
    rcases lt_trichotomy (f (ν + r)) 0 with h | h | h
    · have hpos : 0 < p α := (hx ▸ ha.1.1).2
      have hm := hmax (R.compactReflectionClass h𝔱 ha.1.2 * s) (Finset.mem_univ _)
      have him (Y : 𝔱) : ((ν + r) Y).re = 0 := by
        have hr := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
          (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ) Y
        rw [two_nsmul, LinearMap.add_apply, Complex.add_re] at hr
        rw [LinearMap.add_apply, Complex.add_re, R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hi Y]
        linarith
      rw [R.compactShiftedWeyl_mul] at hm
      change p (act (R.compactReflectionClass h𝔱 ha.1.2) (ν + r) - r) ≤ p ν at hm
      rw [R.compactWeylOnWeights_reflection h𝔱 _ him, R.compactCartanReflectWeight_apply,
        map_sub, map_sub, map_add, map_smul, smul_eq_mul] at hm
      exact False.elim ((mul_neg_of_neg_of_pos h hpos).not_ge (by unfold f; linarith))
    · have he := halt α ha ν
      rw [R.compactCartanReflectWeight_apply, show R.compactCartanCorootEvaluation α (ν + r) = 0 from h,
        zero_smul, sub_zero, add_sub_cancel_right] at he
      exact False.elim (hn' (by linear_combination he / 2))
    · exact h
  obtain ⟨k, hk⟩ := R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
    R.isInnerType_of_connectedSpace h𝔱 ha.1.2.1 hi
  unfold f at hp
  rw [map_add, R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot
    R.isInnerType_of_connectedSpace h𝔱 hΔ ha, hk] at hp
  have hk' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hn0 : 0 ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
  rw [← hk, R.compactCartanCorootEvaluation_apply] at hn0
  exact nonneg_of_mul_nonneg_right hn0 (div_pos (by norm_num) (rootPairing_self_pos R h𝔱 ha.1.2.1))

include hΔ in
/-- A shifted alternating character with integral support and a unique dominant
coefficient of value one is the signed orbit of that weight. -/
theorem eq_signed_compactShiftedWeyl_sum [Fintype W] (Q : AddMonoidAlgebra ℂ V)
    (hint : ∀ μ, Q.coeff μ ≠ 0 → R.IsAnalyticallyIntegral 𝔱 μ)
    (halt : ∀ α, IsSimpleRoot C α → ∀ μ,
      Q.coeff (R.compactCartanReflectWeight α (μ + r) - r) = -Q.coeff μ)
    {ν : V} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (hone : Q.coeff ν = 1)
    (huniq : ∀ μ, R.IsCompactCartanDominantIntegralWeight 𝔱 Δ μ → Q.coeff μ ≠ 0 → μ = ν) :
    Q = ∑ s : W, single (shift s ν) (R.compactWeylSign h𝔱 s : ℂ) := by
  classical
  ext μ
  rw [coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : ∃ s : W, shift s ν = μ
  · obtain ⟨s, rfl⟩ := hm
    rw [Finset.sum_eq_single s]
    · rw [R.compactShiftedWeyl_alternating h𝔱 hΔ Q.coeff halt hν.2, hone, mul_one]
      simp
    · intro u _ hu
      have hn : shift u ν ≠ shift s ν := fun h => hu (R.compactShiftedWeyl_injective h𝔱 hΔ hν h)
      simp [hn]
    · simp
  · have hz : Q.coeff μ = 0 := by
      by_contra hn
      obtain ⟨s, hs, hd⟩ := R.compactShiftedWeyl_exists_dominant h𝔱 hΔ Q.coeff hint halt hn
      apply hm
      refine ⟨s⁻¹, ?_⟩
      rw [← huniq _ hd hs, ← R.compactShiftedWeyl_mul, inv_mul_cancel, R.compactShiftedWeyl_one]
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    have hn : shift u ν ≠ μ := fun h => hm ⟨u, h⟩
    simp [hn]

end Langlands.RealReductive.RealReductiveGroup
