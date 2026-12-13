import Langlands.BaseChange.Unitary.SimilitudeIwahoriMonomial
import Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm
import Langlands.BaseChange.Unitary.PrincipalSeriesRevTwist

/-! # Integral trace correction at an affine endpoint -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open GeneralLinear Matrix ValuativeRel
open scoped WithZero

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "v" => LocalFieldData.discreteValuation (LocalFieldData.ofInstances F)

/-- In the unramified quadratic case, the integral trace attains one. The norm
of a unit congruent to `1 + π` supplies a trace of valuation one if all integral
traces were assumed to lie in the maximal ideal. -/
theorem exists_integral_trace_one [CharZero F] (c : F ≃+* F) (hinv : Function.Involutive c)
    (hc : Continuous c) (hc' : Continuous c.symm) (hu : IsUnramifiedQuadratic
      (LocalFieldData.ofInstances F) c) : ∃ η : F, v η ≤ 1 ∧ η + c η = 1 := by
  have hv (x : F) : v (c x) = v x := discreteValuation_conj c hc hc' x
  obtain ⟨x, hx, ht⟩ : ∃ x : F, v x ≤ 1 ∧ v (x + c x) = 1 := by
    by_contra! h
    have htrace {x : F} (hx : v x ≤ 1) : v (x + c x) < 1 := by
      apply lt_of_le_of_ne _ (h x hx)
      exact ((v).map_add _ _).trans (max_le hx ((hv x).trans_le hx))
    obtain ⟨π, hπ⟩ := hu.2
    have hπ' : v (π : F) < 1 := hπ.trans_lt (by simp)
    have hπ₀ : (π : F) ≠ 0 := (v).ne_zero_iff.mp (hπ.trans_ne WithZero.exp_ne_zero)
    have ht : v (1 + (π : F)) = 1 := by
      rw [(v).map_add_eq_of_lt_left (by simpa only [map_one] using hπ'), map_one]
    have ht₀ : 1 + (π : F) ≠ 0 := (v).ne_zero_iff.mp (ht.trans_ne one_ne_zero)
    have hfix : c (π : F) = π := π.property
    obtain ⟨y, hy⟩ := (exists_mul_conj_eq_iff_even_ord c hc hc' hu
      (by rw [map_add, map_one, hfix]) ht₀).mpr (by
        change Even (-WithZero.log (v (1 + (π : F))))
        rw [ht, WithZero.log_one, neg_zero]
        exact ⟨0, by simp⟩)
    have hy' : v y = 1 := by
      apply (pow_eq_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp
      calc
        v y ^ 2 = v (y * c y) := by rw [map_mul, hv, pow_two]
        _ = 1 := by rw [hy, ht]
    have hsquare : (y - 1) ^ 2 = y * ((y + c y) - (1 + c 1)) - (π : F) := by
      rw [map_one]
      linear_combination -hy
    have hynear : v (y - 1) < 1 := by
      apply (pow_lt_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp
      rw [← map_pow, hsquare]
      apply ((v).map_sub _ _).trans_lt
      rw [max_lt_iff, map_mul, hy', one_mul]
      exact ⟨((v).map_sub _ _).trans_lt (max_lt_iff.mpr ⟨htrace hy'.le, htrace (map_one v).le⟩),
        hπ'⟩
    have hynear' : v (y - 1) ≤ v (π : F) := by
      rw [hπ]
      exact (le_exp_sub_one_iff_lt_exp _ 0).mpr (by simpa using hynear)
    let z := (y - 1) / (π : F)
    have hz : v z ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (lt_of_le_of_ne zero_le
        ((v).ne_zero_iff.mpr hπ₀).symm)).mpr hynear'
    have hz' : y = 1 + (π : F) * z := by
      dsimp [z]
      field_simp
      ring
    have hsum : z + c z + (π : F) * (z * c z) = 1 := by
      apply mul_left_cancel₀ hπ₀
      rw [hz', map_add, map_mul, map_one, hfix] at hy
      linear_combination hy
    have hcross : v ((π : F) * (z * c z)) < 1 := by
      rw [map_mul, map_mul, hv]
      exact mul_lt_one_of_lt_of_le hπ' (mul_le_one' hz hz)
    have hlt := ((v).map_add (z + c z) ((π : F) * (z * c z))).trans_lt
      (max_lt_iff.mpr ⟨htrace hz, hcross⟩)
    rw [hsum, map_one] at hlt
    exact (lt_irrefl _ hlt)
  let t := x + c x
  have ht₀ : t ≠ 0 := (v).ne_zero_iff.mp (ht.trans_ne one_ne_zero)
  have hct : c t = t := by simp [t, hinv x, add_comm]
  refine ⟨x / t, ?_, ?_⟩
  · rw [map_div₀, show v t = 1 from ht, div_one]
    exact hx
  · rw [map_div₀, hct, ← add_div]
    exact div_self ht₀

/-- A lower endpoint entry whose trace has order at least two can be corrected
by an entry of order at least two to obtain an exactly skew parameter. -/
theorem exists_skew_close (c : F ≃+* F) (hinv : Function.Involutive c)
    {η b : F} (hη : v η ≤ 1) (htrace : η + c η = 1)
    (hb : v (b + c b) ≤ WithZero.exp (-2 : ℤ)) :
    ∃ a : F, c a = -a ∧ v (b - a) ≤ WithZero.exp (-2 : ℤ) := by
  refine ⟨b - η * (b + c b), ?_, ?_⟩
  · rw [map_sub, map_mul, map_add, hinv b, add_comm (c b) b]
    linear_combination - (b + c b) * htrace
  · rw [sub_sub_cancel, map_mul, ← one_mul (WithZero.exp (-2 : ℤ))]
    exact mul_le_mul' hη hb

/-- The unitary equation at the lower endpoint of a lower unitriangular
matrix bounds the trace by the square of the maximal ideal. -/
theorem lower_endpoint_trace_le {n : ℕ} (c : F ≃+* F) (hc : Continuous c)
    (hc' : Continuous c.symm) {p : Fin n} (hp : ∀ i, p ≤ i) (hp' : p < p.rev)
    {A : GL (Fin n) F} (hA : A ∈ lowerUnipotent n F) (hfix : revTwist c A = A)
    (hstrict : ∀ i j : Fin n, j < i → v (A.val i j) ≤ WithZero.exp (-1 : ℤ)) :
    v (A.val p.rev p + c (A.val p.rev p)) ≤ WithZero.exp (-2 : ℤ) := by
  classical
  let f (k : Fin n) : F := c (A.val k.rev p) * A.val k p
  have hinv (k : Fin n) : (A⁻¹).val p.rev k = c (A.val k.rev p) := by
    conv_lhs => rw [← hfix, ← map_inv, revTwist_entry, inv_inv, Fin.rev_rev]
  have hsum : ∑ k, f k = 0 := by
    simp only [f, ← hinv, ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_apply_ne hp'.ne']
  have hneq : p.rev ∈ (Finset.univ : Finset (Fin n)).erase p := by
    simp [hp'.ne']
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ p), ← Finset.add_sum_erase _ f hneq] at hsum
  have hdiag := ((mem_lowerUnipotent_iff n F A).mp hA).2
  have htrace : A.val p.rev p + c (A.val p.rev p) =
      - ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase p).erase p.rev, f k := by
    simp only [f, Fin.rev_rev, hdiag, map_one, mul_one, one_mul] at hsum
    linear_combination hsum
  rw [htrace, Valuation.map_neg]
  refine (v).map_sum_le fun k hk => ?_
  have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hkr : k ≠ p.rev := (Finset.mem_erase.mp hk).1
  have hkr' : p < k.rev :=
    lt_of_le_of_ne (hp _) (fun h => hkr (Fin.rev_eq_iff.mp h.symm))
  dsimp only [f]
  rw [map_mul, discreteValuation_conj c hc hc',
    show (-2 : ℤ) = -1 + -1 by decide, WithZero.exp_add]
  exact mul_le_mul' (hstrict _ _ hkr') (hstrict _ _ (lt_of_le_of_ne (hp _) hkp.symm))

end Langlands.BaseChange.Unitary
