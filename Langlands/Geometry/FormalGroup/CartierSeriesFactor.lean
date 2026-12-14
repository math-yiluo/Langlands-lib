import Langlands.Algebra.ArtinHasseTeichmullerNorm
import Langlands.Geometry.FormalGroup.CartierCovectorDiagonals
import Langlands.Geometry.FormalGroup.CartierSeriesProjection

/-! # Projecting a single Artin–Hasse factor in Cartier series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open ArtinHasse WittCovector Filter

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CharP R p] [CommRing S] [CharP S p]

theorem comp_reduce (f : R →+* S) : f.comp (reduce p R) = reduce p S := by
  rw [reduce, reduce, ← RingHom.comp_assoc, RingHom.ext_zmod
    (f.comp (ZMod.castHom (dvd_refl p) R)) (ZMod.castHom (dvd_refl p) S)]

variable (p)
/-- The factor $E_p(r X^{1/p^j})$ in the cut series ring. -/
def ahFactor (j : ℕ) (r : R) : C p R :=
  value (reduce p (C p R)) (monomial _ (Diagonal.exponent_allowed p j) r)

omit [CharP R p] in
private theorem mono_pow (j : ℕ) (r : R) (n : ℕ) :
    ∃ h : Allowed p (n * mesh p j), monomial _ (Diagonal.exponent_allowed p j) r ^ n =
      monomial (n * mesh p j) h (r^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨allowed_zero p, rfl⟩
  | succ n ih =>
    obtain ⟨h, he⟩ := ih
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ⟨h.add (Diagonal.exponent_allowed p j), by rw [he, monomial_mul]; rfl⟩

private theorem cutoff (j : ℕ) : ↑(p^(j+1) : ℕ) * mesh p j = (p : ℚ) := by
  rw [Nat.cast_pow, pow_succ', mul_assoc, show (p : ℚ)^j * mesh p j = 1 from
    (mul_comm _ _).trans (Diagonal.exponent_spec p j), mul_one]

omit [CharP R p] in
theorem mono_cutoff (j : ℕ) (r : R) :
    monomial _ (Diagonal.exponent_allowed p j) r ^ (p^(j+1)) = 0 := by
  obtain ⟨h, e⟩ := mono_pow p j r (p^(j+1))
  rw [e]
  apply ext
  intro q
  rw [coeff_zero, coeff_monomial]
  split
  · rename_i hq
    rw [ite_eq_right (ne_of_lt (hq.trans_eq (cutoff p j).symm))]
  rfl

private theorem coeff_factor (j : ℕ) (r : R) {q : ℚ} (hq : q < p) :
    coeff (ahFactor p j r) q = ∑ n ∈ Finset.range (p^(j+1)),
      if q = n * mesh p j then r^n * reduce p R (PowerSeries.coeff n (ArtinHasse.series p)) else 0 := by
  rw [ahFactor, value_eq_sum _ (mono_cutoff p j r), coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨h, he⟩ := mono_pow p j r n
  rw [he, ← comp_reduce (p := p) (constant p R), RingHom.comp_apply]
  change coeff (_ * monomial 0 (allowed_zero p) _) q = _
  rw [monomial_mul, coeff_monomial, ite_eq_left hq]
  simp only [add_zero]

private theorem coeff_multiple (j : ℕ) (r : R) (n : ℕ) (hn : n * mesh p j < p) :
    coeff (ahFactor p j r) (n * mesh p j) = r^n * reduce p R (PowerSeries.coeff n (ArtinHasse.series p)) := by
  have h : n < p^(j+1) := by
    exact_mod_cast (lt_of_mul_lt_mul_right (hn.trans_eq (cutoff p j).symm) (mesh_pos p j).le)
  rw [coeff_factor p j r hn, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h), ite_eq_left rfl]
  intro m _ hmn
  exact ite_eq_right fun e => hmn (Nat.cast_injective (mul_right_cancel₀ (mesh_pos p j).ne' e.symm))

private theorem coeff_other (j : ℕ) (r : R) {q : ℚ} (hq : q < p)
    (h : ∀ n : ℕ, q ≠ n * mesh p j) : coeff (ahFactor p j r) q = 0 := by
  rw [coeff_factor p j r hq]
  exact Finset.sum_eq_zero fun n _ => ite_eq_right (h n)

theorem ahFactor_projectable (j : ℕ) (r : R) : Projectable (ahFactor p j r) := by
  constructor
  · have hp := (Fact.out : p.Prime).pos
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_multiple p j r 0 (by simp [hp])
  refine ⟨⊥, mesh p j, ⟨1, by simp⟩, mesh_pos p j, ?_⟩
  intro q hq h
  rw [coeff_other p j r (h.trans (mesh_lt p j))]
  · exact Ideal.zero_mem _
  rintro (_|n)
  · simpa using hq.ne'
  exact ne_of_lt (h.trans_le (le_mul_of_one_le_left (mesh_pos p j).le (by simp)))

private theorem grid_piece (j : ℕ) (r : R) {N : ℕ} (hj : j ≤ N) (n : ℕ)
    (hn : n * mesh p N < p) :
    PowerSeries.coeff n (grid p N (coeff (ahFactor p j r))) =
    PowerSeries.coeff n (piece (reduce p R) r (p^(N-j))) := by
  have hp := (Fact.out : p.Prime).pos
  rw [grid_coeff, piece, dite_eq_right (by positivity)]
  by_cases hd : p^(N-j) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
    rw [mul_comm _ m, Nat.cast_mul, mul_assoc, mesh_shift hj] at hn ⊢
    exact coeff_multiple p j r m hn
  rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd]
  apply coeff_other p j r hn
  intro m he
  apply hd
  refine ⟨m, ?_⟩
  apply (Nat.cast_injective (R := ℚ))
  apply mul_right_cancel₀ (mesh_pos p N).ne'
  rw [he, mul_comm _ m, Nat.cast_mul, mul_assoc, mesh_shift hj]

theorem project_ahFactor_coeff (j : ℕ) (r : R) (i : ℕ) :
    (ahFactor_projectable p j r).project.coeff i = if i = j then r else 0 := by
  obtain ⟨N, he, hi, hj⟩ := (((ahFactor_projectable p j r).eventually_coord i).and
    ((eventually_ge_atTop i).and (eventually_ge_atTop j))).exists
  have hp := (Fact.out : p.Prime).pos
  have h : p^(N-i) = p^(N-j) ↔ i = j := by
    rw [pow_right_inj₀ hp (Fact.out : p.Prime).ne_one]
    omega
  simp only [← he, ← h]
  rw [← coord_piece (reduce p R) r (by positivity) (by positivity)]
  apply coord_congr _ (by positivity)
  intro l hl _
  unfold ArtinHasse.term
  congr 1
  apply List.map_congr_left
  intro n hn
  apply grid_piece p j r hj
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl n hn).2) (mesh_pos p N).le)
  rw [mesh_shift hi]
  exact mesh_lt p i

theorem project_ahFactor {k : Type*} [Field k] [CharP k p] (j : ℕ) (r : C p k) :
    (ahFactor_projectable p j r).project = spike j r := by
  apply Full.ext
  intro i
  exact project_ahFactor_coeff p j r i

end Langlands.DieudonneCovectors.CartierSeries
