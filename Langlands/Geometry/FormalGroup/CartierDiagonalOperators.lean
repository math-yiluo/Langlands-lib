import Langlands.Geometry.FormalGroup.CartierCovectorDiagonals

/-! # Operators and the two limits of diagonal sums -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open WittCovector

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "CW" => Full p (C p k)

/-- Regard the fixed family inclusion as a map over the ground field. -/
def fixedAlg (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] : C p k →ₐ[k] Family p k where
  toRingHom := fixed p k
  commutes' r := by
    apply evaluate_ext
    intro n
    change evaluate p k n (fixed p k (algebraMap k (C p k) r)) = _
    rw [evaluate_fixed, AlgHom.commutes]

theorem Converges.const (x : CW) : Converges (fun _ => x) x := by
  refine ⟨Full.map (fixedAlg p k) x, fun n => ?_, ?_⟩
  · apply Full.ext
    intro i
    exact evaluate_fixed _ _
  · apply Full.ext
    intro i
    exact limit_fixed _

/-- Substitution by the p-th power in each member of a family. -/
def familyDilate (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Family p k →ₐ[k] Family p k where
  toRingHom := (dilate p (stable k)).toRingHom
  commutes' r := (dilate p (stable k)).commutes (algebraMap k (stable k) r)

theorem Converges.dilate_map {s : ℕ → CW} {x : CW} (hs : Converges s x) :
    Converges (fun n => Full.map (dilate p k) (s n)) (Full.map (dilate p k) x) := by
  obtain ⟨z, hz, rfl⟩ := hs
  refine ⟨Full.map (familyDilate p k) z, fun n => ?_, ?_⟩
  · simp only [← hz]
    apply Full.ext
    intro j
    apply ext
    intro q
    change coeff (evaluate p k n (dilate p (stable k) (z.coeff j))) q =
      coeff (dilate p k (evaluate p k n (z.coeff j))) q
    rw [coeff_evaluate, coeff_dilate, coeff_dilate]
    split
    · rw [coeff_evaluate]
    · rfl
  · apply Full.ext
    intro j
    apply ext
    intro q
    change coeff (limit p k (dilate p (stable k) (z.coeff j))) q =
      coeff (dilate p k (limit p k (z.coeff j))) q
    rw [coeff_limit, coeff_dilate, coeff_dilate]
    split
    · rw [coeff_limit]
    · exact map_zero _

namespace Diagonal

private theorem transport (L : CW →+ CW) (hL : ∀ {s : ℕ → CW} {x}, Converges s x →
    Converges (fun n => L (s n)) (L x)) {u v u' v' : ℕ → CW} {x y x' y' : CW}
    (hu : Converges (fun n => ∑ i ∈ Finset.range n, u i) x)
    (hv : Converges (fun n => ∑ i ∈ Finset.range n, v i) y)
    (hu' : Converges (fun n => ∑ i ∈ Finset.range n, u' i) x')
    (hv' : Converges (fun n => ∑ i ∈ Finset.range n, v' i) y')
    (h₁ : ∀ i, L (u (i+1)) = u' i) (h₂ : L (u 0) = v' 0)
    (h₃ : ∀ j, L (v j) = v' (j+1)) : L (x+y) = x'+y' := by
  have he : L x = x' + v' 0 := by
    apply (hL hu).unique_of_shift (hu'.add (Converges.const (v' 0))) 1 0
    intro n
    simp only [Finset.sum_range_succ', map_add, map_sum, h₁, h₂, Nat.add_zero]
  have hf : L y + v' 0 = y' := by
    apply ((hL hv).add (Converges.const (v' 0))).unique_of_shift hv' 0 1
    intro n
    simp only [Finset.sum_range_succ', map_sum, h₃, Nat.add_zero]
  rw [map_add, he, ← hf]
  abel

variable {a b : ℕ → ℕ → k} {z z' : Full p (C p k)}

/-- Moving all rows one step toward zero, killing the original row zero. -/
theorem Expands.row_shift (hz : Expands p a z) (hz' : Expands p b z')
    (L : CW →+ CW) (hL : ∀ {s : ℕ → CW} {x}, Converges s x →
      Converges (fun n => L (s n)) (L x))
    (f : C p k → C p k) (hf : ∀ x j, (L x).coeff j = f (x.coeff j))
    (h0 : f 0 = 0) (hk : ∀ c, f (term p 0 c) = 0)
    (ht : ∀ i j, f (term p (i+1) (a (i+1) j)) = term p i (b i j)) : L z = z' := by
  obtain ⟨m, x, y, hm, hx, hy, rfl⟩ := hz
  obtain ⟨l, x', y', hl, hx', hy', rfl⟩ := hz'
  have h (j : ℕ) : L (ray p a m 0 j) = ray p b l 0 (j+1) := by
    apply Full.ext
    intro t
    rw [hf, ray_coeff p hm, ray_coeff p hl, zero_add, zero_add]
    rcases lt_trichotomy j t with h|h|h
    · rw [ite_eq_left h.le, ite_eq_left (show j+1 ≤ t from h), show t-j = (t-(j+1))+1 by omega, ht]
    · subst t
      simp [hk]
    · rw [ite_eq_right (by omega), h0, ite_eq_right (by omega)]
  unfold horizontal at hx hx'
  unfold vertical at hy hy'
  refine transport L hL hx hy hx' hy' ?_ (h 0) (fun j => h (j+1))
  intro i
  apply Full.ext
  intro j
  simp only [hf, ray_coeff p hm, ray_coeff p hl, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [show i+1+j = (i+j)+1 by omega, ht]

theorem Expands.frobenius (hz : Expands p a z) (hz' : Expands p b z')
    (hb : ∀ i j, b i j = a (i+1) j ^ p) : Full.frobenius (k := k) z = z' := by
  refine hz.row_shift hz' (Full.frobenius (k := k)).toAddMonoidHom
    (fun hs => hs.frobenius) (· ^ p) (fun _ _ => rfl) (zero_pow (Fact.out : p.Prime).ne_zero)
    (term_pow_zero p) ?_
  intro i j
  rw [hb, term_pow_succ]

omit [CharP k p] [PerfectRing k p] in
private theorem dilate_term_zero (c : k) : dilate p k (term p 0 c) = 0 := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  ext q
  rw [coeff_dilate, coeff_term, coeff_zero]
  split
  · rename_i h
    rw [ite_eq_right]
    simp only [exponent, pow_zero, inv_one]
    exact ne_of_lt ((div_lt_one hp).mpr h)
  · rfl

omit [CharP k p] [PerfectRing k p] in
private theorem dilate_term_succ (c : k) (i : ℕ) :
    dilate p k (term p (i+1) c) = term p i c := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he (q : ℚ) : q / p = exponent p (i+1) ↔ q = exponent p i := by
    rw [div_eq_iff hp.ne']
    simp only [exponent, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  ext q
  simp only [coeff_dilate, coeff_term, he]
  by_cases h : q = exponent p i
  · simp [h, exponent_lt]
  · simp [h]

theorem Expands.dilate (hz : Expands p a z) (hz' : Expands p b z')
    (hb : ∀ i j, b i j = a (i+1) j) : Full.map (dilate p k) z = z' := by
  refine hz.row_shift hz' (Full.map (CartierSeries.dilate p k)).toAddMonoidHom
    (fun hs => hs.dilate_map) (CartierSeries.dilate p k) (fun _ _ => rfl)
    (map_zero _) dilate_term_zero ?_
  intro i j
  rw [hb, dilate_term_succ]

theorem Expands.verschiebung (hz : Expands p a z) (hz' : Expands p b z')
    (hb : ∀ i j, b i j = a i (j+1)) : Full.verschiebung (k := k) z = z' := by
  obtain ⟨m, x, y, hm, hx, hy, rfl⟩ := hz
  obtain ⟨l, x', y', hl, hx', hy', rfl⟩ := hz'
  have h (j : ℕ) : Full.verschiebung (k := k) (ray p a m 0 (j+1)) = ray p b l 0 j := by
    apply Full.ext
    intro t
    simp only [Full.verschiebung_coeff, ray_coeff p hm, ray_coeff p hl, Nat.add_le_add_iff_right,
      Nat.add_sub_add_right, hb]
  unfold horizontal at hx hx'
  unfold vertical at hy hy'
  rw [add_comm x y, add_comm x' y']
  refine transport (Full.verschiebung (k := k)).toAddMonoidHom
    (fun hs => hs.verschiebung) hy hx hy' hx' (fun j => h (j+1)) (h 0) ?_
  intro i
  apply Full.ext
  intro j
  change (Full.verschiebung (k := k) (ray p a m i 0)).coeff j = _
  simp only [Full.verschiebung_coeff, ray_coeff p hm, ray_coeff p hl, Nat.zero_le,
    ite_true, Nat.sub_zero, hb, show i+(j+1) = i+1+j by omega]

end Diagonal
end Langlands.DieudonneCovectors.CartierSeries
