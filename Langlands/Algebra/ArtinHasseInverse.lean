import Langlands.Algebra.ArtinHasseConstant

/-! # Inverting Artin–Hasse evaluation on nilpotents -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  (a : ℤ_[p] →+* R)

private theorem value_sub_factor {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (I : Ideal R) (hxi : x ∈ I) (hyi : y ∈ I) :
    ∃ z ∈ I, value a x - value a y = (x-y) * (1+z) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hd (i : ℕ) : ∃ t ∈ I, x^(i+2) - y^(i+2) = (x-y)*t := by
    obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow x y (i+1)
    refine ⟨x*u + y^(i+1), I.add_mem (I.mul_mem_right _ hxi)
      (I.pow_mem_of_mem hyi _ (by omega)), ?_⟩
    calc
      _ = x*(x^(i+1)-y^(i+1)) + (x-y)*y^(i+1) := by ring
      _ = _ := by rw [hu]; ring
  choose t ht he using hd
  let c (i : ℕ) := a (coeff (i+2) (series p))
  refine ⟨∑ i ∈ Finset.range (m+n), t i * c i,
    I.sum_mem fun i _ => I.mul_mem_right _ (ht i), ?_⟩
  rw [value_eq_sum a (pow_eq_zero_of_le (show m ≤ m+n+2 by omega) hm),
    value_eq_sum a (pow_eq_zero_of_le (show n ≤ m+n+2 by omega) hn), ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, sub_self, add_zero, zero_add, pow_one, series_linear, map_one, mul_one,
    ← sub_mul, he, mul_assoc, mul_add, Finset.mul_sum, c]
  ring

theorem value_inj {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : value a x = value a y) : x = y := by
  obtain ⟨z,hz,he⟩ := value_sub_factor a hx hy (nilradical R) hx hy
  rw [h, sub_self] at he
  exact sub_eq_zero.mp ((show IsNilpotent z from hz).isUnit_one_add.mul_right_cancel
    (he.symm.trans (zero_mul _).symm))

private theorem nil_of_multiple {x y : R} (h : IsNilpotent x) (hxy : x ∣ y) : IsNilpotent y := by
  obtain ⟨z, rfl⟩ := hxy
  exact (nilradical R).mul_mem_right z h

private theorem value_approx {u : R} (hu : IsNilpotent (u-1)) (n : ℕ) :
    ∃ x : R, (u-1) ∣ x ∧ (u-1)^(n+1) ∣ u - value a x := by
  induction n with
  | zero => exact ⟨0, dvd_zero _, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := ih
    let e := u - value a x
    have hed : u-1 ∣ e := dvd_trans (dvd_pow_self _ (by omega : n+1 ≠ 0)) he
    have hne : u-1 ∣ x + e := dvd_add hx hed
    refine ⟨x + e, hne, ?_⟩
    obtain ⟨z, hz, h⟩ := value_sub_factor a (nil_of_multiple hu hne) (nil_of_multiple hu hx)
      (Ideal.span {u-1}) (Ideal.mem_span_singleton.mpr hne) (Ideal.mem_span_singleton.mpr hx)
    have heq : u - value a (x+e) = -(e*z) := by
      rw [add_sub_cancel_left] at h
      unfold e at *
      linear_combination -h
    rw [heq, dvd_neg, pow_succ]
    exact mul_dvd_mul he (Ideal.mem_span_singleton.mp hz)

theorem exists_value {u : R} (hu : IsNilpotent (u-1)) :
    ∃ x : R, IsNilpotent x ∧ value a x = u := by
  obtain ⟨x, hx, he⟩ := value_approx a hu (nilpotencyClass (u-1))
  rw [pow_succ, pow_nilpotencyClass hu, zero_mul, zero_dvd_iff, sub_eq_zero] at he
  exact ⟨x, nil_of_multiple hu hx, he.symm⟩

/-- The unique nilpotent with the given Artin–Hasse value. -/
def inverseValue (u : R) (hu : IsNilpotent (u-1)) : R := (exists_value a hu).choose

variable {u : R} (hu : IsNilpotent (u-1))

theorem inverseValue_nil : IsNilpotent (inverseValue a u hu) := (exists_value a hu).choose_spec.1

@[simp] theorem value_inverseValue : value a (inverseValue a u hu) = u :=
  (exists_value a hu).choose_spec.2

theorem map_inverseValue (b : R →+* S) (hv : IsNilpotent (b u-1)) :
    b (inverseValue a u hu) = inverseValue (b.comp a) (b u) hv := by
  apply value_inj (b.comp a) ((inverseValue_nil a hu).map b) (inverseValue_nil _ hv)
  rw [← map_value _ _ (inverseValue_nil a hu), value_inverseValue, value_inverseValue]

end Langlands.ArtinHasse
