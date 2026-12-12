import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.Finite.Basic

/-! # Continuity of ring homomorphisms between nonarchimedean local fields

See `RingHomContinuity.md`.
-/

noncomputable section

set_option autoImplicit false

open Topology Filter ValuativeRel Polynomial WithZero

namespace Langlands.LocalFieldRingHom

section Source

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- One of `2` and `3` is a unit for the valuation. -/
theorem exists_natCast_valuation_eq_one :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ valuation K (ℓ : K) = 1 := by
  have h2 : valuation K (2 : K) ≤ 1 := by
    have h := (valuation K).map_add (1 : K) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have h3 : valuation K (3 : K) ≤ 1 := by
    have h := (valuation K).map_add (2 : K) 1
    rw [show (2 : K) + 1 = 3 by norm_num, map_one] at h
    exact h.trans (max_le h2 le_rfl)
  by_cases h : valuation K (2 : K) = 1
  · exact ⟨2, le_rfl, by simpa using h⟩
  · refine ⟨3, by norm_num, ?_⟩
    by_contra h'
    have hlt2 : valuation K (2 : K) < 1 := lt_of_le_of_ne h2 h
    have hlt3 : valuation K (3 : K) < 1 := lt_of_le_of_ne h3 (by simpa using h')
    have h1 := (valuation K).map_sub (3 : K) 2
    rw [show (3 : K) - 2 = 1 by norm_num, map_one] at h1
    exact lt_irrefl _ (h1.trans_lt (max_lt hlt3 hlt2))

/-- Hensel's lemma for `X ^ m - u`: a principal unit has an `m`-th root when `m` is a unit. -/
theorem exists_pow_eq_of_valuation_sub_one_lt_one {u : K} (hu : valuation K (u - 1) < 1)
    {m : ℕ} (hm : valuation K (m : K) = 1) : ∃ z : K, z ^ m = u := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  have hint := Valuation.integer.integers (valuation K)
  have hu1 : valuation K u ≤ 1 := by
    have h := (valuation K).map_add (u - 1) 1
    rw [sub_add_cancel, map_one] at h
    exact h.trans (max_le hu.le le_rfl)
  let u' : 𝒪[K] := ⟨u, hu1⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have heval : (X ^ m - C u').eval 1 ∈ 𝓂[K] := by
    simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hint.isUnit_iff_valuation_eq_one]
    change valuation K (1 - u) ≠ 1
    rw [Valuation.map_sub_swap]
    exact hu.ne
  have hder : IsUnit (Ideal.Quotient.mk 𝓂[K] ((X ^ m - C u').derivative.eval 1)) := by
    refine IsUnit.map _ ?_
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X, one_pow, mul_one]
    rw [hint.isUnit_iff_valuation_eq_one]
    simpa using hm
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (X ^ m - C u')
    (monic_X_pow_sub_C u' hm0) 1 heval hder
  refine ⟨(a : K), ?_⟩
  have h0 : a ^ m - u' = 0 := by simpa [IsRoot] using ha
  have h1 : ((a ^ m - u' : 𝒪[K]) : K) = 0 := by rw [h0]; rfl
  simpa [sub_eq_zero, u'] using h1

end Source

section Target

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- A nonzero element with `ℓ ^ n`-th roots for every `n` has valuation one. -/
theorem valuation_eq_one_of_forall_exists_pow_eq {y : L} (hy : y ≠ 0) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : ∀ n : ℕ, ∃ z : L, z ^ (ℓ ^ n) = y) : valuation L y = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L
  have hne (w : L) (hw : w ≠ 0) : e (valuation L w) ≠ 0 := by
    intro h0
    apply hw
    have h1 : valuation L w = 0 := e.injective (h0.trans (map_zero e).symm)
    simpa using h1
  have hk (n : ℕ) : ((ℓ ^ n : ℕ) : ℤ) ∣ log (e (valuation L y)) := by
    obtain ⟨z, hz⟩ := h n
    refine ⟨log (e (valuation L z)), ?_⟩
    rw [← hz, map_pow, map_pow, log_pow, nsmul_eq_mul]
  have hk0 : log (e (valuation L y)) = 0 := by
    by_contra hk0
    set k := log (e (valuation L y))
    have hd := Int.natAbs_dvd_natAbs.mpr (hk k.natAbs)
    rw [Int.natAbs_natCast] at hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hd
    have hlt : k.natAbs < ℓ ^ k.natAbs :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hℓ _)
    omega
  have h1 : e (valuation L y) = 1 := by
    rw [← exp_log (hne y hy), hk0, exp_zero]
  exact e.injective (h1.trans (map_one e).symm)

/-- In a nonarchimedean local field, some power of an element of valuation below one lies
below any given nonzero value. -/
theorem exists_pow_lt {a r : ValueGroupWithZero L} (ha0 : a ≠ 0) (ha : a < 1) (hr : r ≠ 0) :
    ∃ N : ℕ, a ^ N < r := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L
  have hea : e a ≠ 0 := fun h => ha0 (e.injective (h.trans (map_zero e).symm))
  have her : e r ≠ 0 := fun h => hr (e.injective (h.trans (map_zero e).symm))
  have hla : log (e a) < 0 := by
    have h1 : e a < 1 := by simpa using e.strictMono ha
    have h2 := (log_lt_log hea one_ne_zero).mpr h1
    simpa using h2
  refine ⟨(log (e r)).natAbs + 1, ?_⟩
  apply e.strictMono.lt_iff_lt.mp
  rw [map_pow]
  have hpow : e a ^ ((log (e r)).natAbs + 1) ≠ 0 := pow_ne_zero _ hea
  rw [← log_lt_log hpow her, log_pow, nsmul_eq_mul]
  have hs : log (e a) ≤ -1 := by omega
  push_cast
  have h1 := mul_nonneg (add_nonneg (abs_nonneg (log (e r))) zero_le_one)
    (by linarith : (0 : ℤ) ≤ -1 - log (e a))
  nlinarith [neg_abs_le (log (e r))]

end Target

section Map

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- A ring homomorphism maps principal units to units of the integers. -/
theorem valuation_map_one_add (f : K →+* L) {x : K} (hx : valuation K x < 1) :
    valuation L (f (1 + x)) = 1 := by
  obtain ⟨ℓ, hℓ, hv⟩ := exists_natCast_valuation_eq_one (K := K)
  have hne : (1 + x) ≠ 0 := by
    intro h
    have hx1 : x = -1 := by linear_combination h
    rw [hx1, Valuation.map_neg, map_one] at hx
    exact lt_irrefl _ hx
  refine valuation_eq_one_of_forall_exists_pow_eq ((map_ne_zero f).mpr hne) hℓ fun n => ?_
  obtain ⟨z, hz⟩ := exists_pow_eq_of_valuation_sub_one_lt_one (u := 1 + x)
    (by simpa using hx) (m := ℓ ^ n) (by rw [Nat.cast_pow, map_pow, hv, one_pow])
  exact ⟨f z, by rw [← map_pow, hz]⟩

/-- A ring homomorphism maps the maximal ideal into the maximal ideal. -/
theorem valuation_map_lt_one (f : K →+* L) {x : K} (hx : valuation K x < 1) :
    valuation L (f x) < 1 := by
  by_contra hge
  push Not at hge
  rcases hge.lt_or_eq with hgt | heq
  · have h1 := valuation_map_one_add f hx
    rw [map_add, map_one] at h1
    have h2 : valuation L (1 + f x) = valuation L (f x) :=
      Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])
    rw [h1] at h2
    exact lt_irrefl _ (h2 ▸ hgt)
  · have hint := Valuation.integer.integers (valuation L)
    let y : 𝒪[L] := ⟨f x, heq.symm.le⟩
    have hyu : IsUnit y := hint.isUnit_iff_valuation_eq_one.mpr heq.symm
    let := Fintype.ofFinite 𝓀[L]
    have hres : IsLocalRing.residue 𝒪[L] y ≠ 0 := (hyu.map _).ne_zero
    have hpow := FiniteField.pow_card_sub_one_eq_one _ hres
    have hmem : y ^ (Fintype.card 𝓀[L] - 1) - 1 ∈ 𝓂[L] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hpow, map_one, sub_self]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hint.isUnit_iff_valuation_eq_one]
      at hmem
    have hlt' := lt_of_le_of_ne (hint.map_le_one _) hmem
    have hlt : valuation L (f x ^ (Fintype.card 𝓀[L] - 1) - 1) < 1 := by
      exact hlt'
    have hq : 2 ≤ Fintype.card 𝓀[L] := Fintype.one_lt_card
    have hx' : valuation K (-x ^ (Fintype.card 𝓀[L] - 1)) < 1 := by
      rw [Valuation.map_neg, map_pow]
      exact pow_lt_one₀ zero_le hx (by omega)
    have h1 := valuation_map_one_add f hx'
    rw [map_add, map_one, map_neg, map_pow, ← sub_eq_add_neg, Valuation.map_sub_swap] at h1
    exact lt_irrefl _ (h1 ▸ hlt)

/-- Every ring homomorphism between nonarchimedean local fields is continuous. -/
theorem continuous_ringHom (f : K →+* L) : Continuous f := by
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero, (IsValuativeTopology.hasBasis_nhds_zero' K).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero' L)]
  intro r hr
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  have hfϖ : valuation L (f ϖ) < 1 := valuation_map_lt_one f hϖ1
  have hfϖ0 : f ϖ ≠ 0 := (map_ne_zero f).mpr hϖ0
  obtain ⟨N, hN⟩ := exists_pow_lt (by simpa using hfϖ0) hfϖ hr
  have hvϖ : valuation K ϖ ^ N ≠ 0 := pow_ne_zero _ (by simpa using hϖ0)
  refine ⟨valuation K ϖ ^ N, hvϖ, fun x hx => ?_⟩
  have hx' : valuation K (x / ϖ ^ N) < 1 := by
    rw [map_div₀, map_pow]
    exact (div_lt_one₀ (zero_lt_iff.mpr hvϖ)).mpr hx
  have h2 := valuation_map_lt_one f hx'
  have hfN : valuation L (f ϖ) ^ N ≠ 0 := pow_ne_zero _ (by simpa using hfϖ0)
  rw [map_div₀, map_pow, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr hfN)] at h2
  exact h2.trans hN

/-- A ring homomorphism between nonarchimedean local fields, as a continuous map. -/
def toContinuousMap (f : K →+* L) : C(K, L) :=
  ⟨f, continuous_ringHom f⟩

@[simp]
theorem toContinuousMap_apply (f : K →+* L) (x : K) : toContinuousMap f x = f x :=
  rfl

/-- A ring homomorphism reflects the valuation ring: if the image of `x` is integral, then so
is `x`. -/
theorem valuation_le_one_of_map (f : K →+* L) {x : K} (h : valuation L (f x) ≤ 1) :
    valuation K x ≤ 1 := by
  by_contra hx
  push Not at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hinv : valuation K x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx
  have h1 := valuation_map_lt_one f hinv
  rw [map_inv₀, map_inv₀] at h1
  have hpos : 0 < valuation L (f x) := by
    simpa [zero_lt_iff] using (map_ne_zero f).mpr hx0
  exact absurd h (not_le.mpr ((inv_lt_one₀ hpos).mp h1))

end Map

section Product

variable {J : Type*} [Finite J] {B : J → Type*} [∀ j, Field (B j)]

/-- A ring homomorphism from a finite product of fields to a field factors through one
coordinate. -/
theorem exists_eq_comp_eval {B' : Type*} [Field B'] (g : (∀ j, B j) →+* B') :
    ∃ (j : J) (g' : B j →+* B'), ∀ x, g x = g' (x j) := by
  classical
  let := Fintype.ofFinite J
  have hidem (j : J) : g (Pi.single j 1) = 0 ∨ g (Pi.single j 1) = 1 := by
    refine IsIdempotentElem.iff_eq_zero_or_one.mp ?_
    change g (Pi.single j 1) * g (Pi.single j 1) = g (Pi.single j 1)
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have hsum : ∑ j, Pi.single j ((1 : ∀ j, B j) j) = (1 : ∀ j, B j) :=
    Finset.univ_sum_single 1
  obtain ⟨j, hj⟩ : ∃ j, g (Pi.single j 1) = 1 := by
    by_contra hno
    push Not at hno
    have h0 : g 1 = 0 := by
      rw [← hsum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact (hidem j).resolve_right (hno j)
    exact one_ne_zero (h0 ▸ (map_one g).symm)
  let g' : B j →+* B' :=
    { toFun := fun b => g (Pi.single j b)
      map_one' := hj
      map_mul' := fun a b => by rw [Pi.single_mul, map_mul]
      map_zero' := by simp
      map_add' := fun a b => by rw [Pi.single_add, map_add] }
  refine ⟨j, g', fun x => ?_⟩
  have hx : x * Pi.single j 1 = Pi.single j (x j) := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  change g x = g (Pi.single j (x j))
  rw [← hx, map_mul, hj, mul_one]

variable [∀ j, TopologicalSpace (B j)] [∀ j, ValuativeRel (B j)]
  [∀ j, IsNonarchimedeanLocalField (B j)]
  {J' : Type*} {B' : J' → Type*} [∀ k, Field (B' k)] [∀ k, TopologicalSpace (B' k)]
  [∀ k, ValuativeRel (B' k)] [∀ k, IsNonarchimedeanLocalField (B' k)]

/-- Every ring homomorphism between products of nonarchimedean local fields, the source
product finite, is continuous. -/
theorem continuous_ringHom_pi (ρ : (∀ j, B j) →+* (∀ k, B' k)) : Continuous ρ := by
  refine continuous_pi fun k => ?_
  obtain ⟨j, g', hg⟩ := exists_eq_comp_eval ((Pi.evalRingHom B' k).comp ρ)
  have h : (fun x => ρ x k) = g' ∘ fun x => x j := funext hg
  rw [h]
  exact (continuous_ringHom g').comp (continuous_apply j)

/-- An injective ring homomorphism between products of nonarchimedean local fields, the source
product finite, reflects the product of the valuation rings. -/
theorem valuation_le_one_of_injective_pi (ρ : (∀ j, B j) →+* (∀ k, B' k))
    (hρ : Function.Injective ρ) {x : ∀ j, B j} (h : ∀ k, valuation (B' k) (ρ x k) ≤ 1)
    (j : J) : valuation (B j) (x j) ≤ 1 := by
  classical
  obtain ⟨k, g', hg⟩ : ∃ k, ∃ g' : B j →+* B' k, ∀ y, ρ y k = g' (y j) := by
    by_contra hno
    push Not at hno
    have hne : (Pi.single j 1 : ∀ j, B j) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 j
      simp at h1
    apply hne
    apply hρ
    rw [map_zero]
    funext k
    obtain ⟨j', g', hg⟩ := exists_eq_comp_eval ((Pi.evalRingHom B' k).comp ρ)
    by_cases hj : j' = j
    · subst hj
      obtain ⟨y, hy⟩ := hno k g'
      exact absurd (hg y) hy
    · change ((Pi.evalRingHom B' k).comp ρ) (Pi.single j 1) = 0
      rw [hg, Pi.single_eq_of_ne hj, map_zero]
  exact valuation_le_one_of_map g' (by rw [← hg]; exact h k)

end Product

end Langlands.LocalFieldRingHom
