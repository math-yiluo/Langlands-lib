import Langlands.Geometry.FormalGroup.CartierSeriesSubstitution
import Langlands.Algebra.ArtinHasseSupport
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Domain

/-! # Scalar extension and roots of unity for the series norm identities -/

noncomputable section
universe u
namespace Langlands.DieudonneCovectors.CartierSeries
open ArtinHasse

variable (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K]

section Extension
variable [Algebra k K] [Algebra k (C p K)] [IsScalarTower k K (C p K)]

/-- Extend the scalar coefficients of a fractional series to a field extension. -/
def extendSeries : C p k →ₐ[k] C p K where
  __ := CartierSeries.map p (algebraMap k K)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k K (C p K) c]
    apply CartierSeries.ext
    intro q
    change coeff (CartierSeries.map p (algebraMap k K) (algebraMap k (C p k) c)) q = _
    rw [coeff_map, coeff_algebraMap, coeff_algebraMap]
    split <;> simp

@[simp] theorem coeff_extendSeries (x : C p k) (q : ℚ) :
    coeff (extendSeries p k K x) q = algebraMap k K (coeff x q) :=
  coeff_map p _ x q

end Extension

private theorem exists_divisor (s : ℚ) (hs : 0 < s) (hsp : s < p)
    (hne : ∀ i, s ≠ mesh p i) {n m : ℕ} (hm : s * (p : ℚ)^n = m) :
    ∃ d : ℕ, d.Prime ∧ d ∣ m ∧ d ≠ p := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans hp
  have hm0 : m ≠ 0 := by
    have : 0 < (m : ℚ) := hm ▸ mul_pos hs (pow_pos hp0 n)
    exact_mod_cast this.ne'
  by_contra! h
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) hm0 (fun {d} hd hd' => h d hd hd')
  rw [he, Nat.cast_pow] at hm
  let t := m.primeFactorsList.length
  have htn : t ≤ n := by
    by_contra! hn
    have ht : (p : ℚ) ^ (n + 1) ≤ (p : ℚ) ^ t := pow_le_pow_right₀ hp.le hn
    rw [pow_succ', ← hm] at ht
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hsp (pow_pos hp0 n))) ht
  apply hne (n-t)
  rw [mesh, ← one_div, eq_div_iff (pow_ne_zero _ hp0.ne')]
  apply mul_right_cancel₀ (pow_ne_zero t hp0.ne')
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htn, one_mul]
  exact hm

variable [CharP k p] [CharP K p] [PerfectRing K p] [IsAlgClosed K]

/-- Away from the exponents `mesh p i`, one can fix the specified exponent by
a family of weights whose Teichmüller sums vanish at every depth. -/
theorem exists_norm_roots (s : ℚ) (hs : 0 < s) (hsp : s < p) (ha : Allowed p s)
    (hne : ∀ i, s ≠ mesh p i) :
    ∃ d : ℕ, IsUnit (d : k) ∧ ∃ (r : Fin d → ℕ → K) (hr : ∀ i j, (r i (j+1))^p = r i j),
      (∀ i, (Weight.ofRoots p (r i) (hr i)).val s = 1) ∧
        ∀ j, (∑ i, WittVector.teichmuller p (r i j)) = 0 := by
  obtain ⟨n, m, hm⟩ := ha.2
  obtain ⟨d, hd, hdvd, hdp⟩ := exists_divisor p s hs hsp hne hm
  have hnd : ¬ p ∣ d := fun h => hdp ((Nat.prime_dvd_prime_iff_eq Fact.out hd).mp h).symm
  have hu : IsUnit (d : k) := isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff k p d).mp hnd)
  let : NeZero (d : K) := ⟨mt (CharP.cast_eq_zero_iff K p d).mp hnd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
  let σ := (_root_.frobeniusEquiv K p).symm
  let z (j : ℕ) := (σ ^ j) ζ
  have hz (j : ℕ) : IsPrimitiveRoot (z j) d := hζ.map_of_injective (σ ^ j).injective
  have hsuc (j : ℕ) : z (j+1)^p = z j := by
    unfold z
    rw [pow_succ']
    exact (_root_.frobeniusEquiv K p).apply_symm_apply _
  let r (i : Fin d) (j : ℕ) := z j ^ i.val
  have hr (i : Fin d) (j : ℕ) : r i (j+1)^p = r i j := by
    unfold r
    rw [← pow_mul, mul_comm, pow_mul, hsuc]
  refine ⟨d, hu, r, hr, ?_, ?_⟩
  · intro i
    rw [Weight.ofRoots_val (r i) (hr i) hs.le hm]
    unfold r
    rw [← pow_mul, mul_comm, pow_mul, ((hz n).pow_eq_one_iff_dvd m).mpr hdvd, one_pow]
  · intro j
    have hi : Function.Injective (WittVector.teichmuller p (R := K)) := by
      intro x y he
      simpa only [WittVector.teichmuller_coeff_zero] using
        congrArg (fun w : WittVector p K => w.coeff 0) he
    have ht := ((hz j).map_of_injective hi).geom_sum_eq_zero hd.one_lt
    simpa only [r, map_pow, Fin.sum_univ_eq_sum_range] using ht

end Langlands.DieudonneCovectors.CartierSeries
