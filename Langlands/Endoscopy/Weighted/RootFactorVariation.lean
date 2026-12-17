import Langlands.Endoscopy.Weighted.RootExponential
import Langlands.Endoscopy.Weighted.RootFactor
import Mathlib.Algebra.Ring.GeomSum

/-! # Variation of restricted root factors on an exponential neighbourhood -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open IsUltrametricDist NormedSpace

variable {E : Type*} [NormedField E] {p : ℕ} {ζ x : E}

/-- Finite order prime to the residue characteristic. -/
def PrimeToRoot (p : ℕ) (ζ : E) : Prop := ∃ n : ℕ, ¬p ∣ n ∧ ζ ^ n = 1

/-- Tameness expressed as triviality on principal units. -/
def TameRootCharacter (χ : E →*₀ ℂ) : Prop := ∀ z : E, ‖z - 1‖ < 1 → χ z = 1

theorem PrimeToRoot.norm (h : PrimeToRoot p ζ) : ‖ζ‖ = 1 := by
  obtain ⟨n, hn, he⟩ := h
  have hn0 : n ≠ 0 := fun h0 => hn (h0.symm ▸ dvd_zero p)
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp
  rw [← norm_pow, he, norm_one]

variable [hp' : Fact p.Prime]

theorem PrimeToRoot.neg (h : PrimeToRoot p ζ) (ho : 2 < p) : PrimeToRoot p (-ζ) := by
  obtain ⟨n, hn, he⟩ := h
  refine ⟨2 * n, hp'.out.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) ho) hn, ?_⟩
  rw [pow_mul, neg_sq, ← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]

variable [CharZero E] [IsUltrametricDist E]

/-- Distinct prime-to-`p` roots of unity remain distinct after reduction,
here in the form needed for the factor of `ζ - 1`. -/
theorem PrimeToRoot.norm_sub_one (h : PrimeToRoot p ζ) (hp : ‖(p : E)‖ < 1) (hne : ζ ≠ 1) :
    ‖ζ - 1‖ = 1 := by
  have hu := h.norm
  refine le_antisymm ?_ (le_of_not_gt fun hlt => ?_)
  · simpa [sub_eq_add_neg, hu] using norm_add_le_max ζ (-1)
  have hpow : ∀ j : ℕ, ‖ζ ^ j - 1‖ < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ζ ^ (j + 1) - 1 = ζ * (ζ ^ j - 1) + (ζ - 1) by ring]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ hlt)
      rwa [norm_mul, hu, one_mul]
  have hs : ∀ m : ℕ, ‖(∑ j ∈ Finset.range m, ζ ^ j) - (m : E)‖ < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (norm_add_le_max _ _).trans_lt (max_lt ih (hpow _))
  obtain ⟨n, hn, he⟩ := h
  have hgeom := geom_sum_mul ζ n
  rw [he, sub_self] at hgeom
  have hz := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  have hc := hs n
  rw [hz, zero_sub, norm_neg, norm_natCast_eq_one_of_not_dvd hp hn] at hc
  exact lt_irrefl _ hc

variable [CompleteSpace E] {χ : E →*₀ ℂ}

open scoped Classical in
/-- Linear term at one and constant term elsewhere. -/
def rootDifference (ζ x : E) : E := if ζ = 1 then x else ζ - 1

theorem TameRootCharacter.sub_one (hχ : TameRootCharacter χ) (hp : ‖(p : E)‖ < 1)
    (hζ : PrimeToRoot p ζ) (hx : x ∈ rootExpDisk p E) :
    χ (ζ * exp x - 1) = χ (rootDifference ζ x) := by
  classical
  unfold rootDifference
  split
  next he =>
    rw [he, one_mul, ← rootExpSlope_mul hp hx, map_mul,
      hχ _ (norm_rootExpSlope_sub_one_lt hp hx), one_mul]
  next hn =>
    have hne := sub_ne_zero.mpr hn
    have hsmall : ‖x‖ < 1 := by
      by_contra! hu
      exact (not_lt_of_ge (one_le_pow₀ hu (n := p - 1)))
        ((show ‖x‖ ^ (p - 1) < ‖(p : E)‖ from hx).trans hp)
    have hc : ‖(ζ * exp x - 1) / (ζ - 1) - 1‖ < 1 := by
      rw [div_sub_one hne, show ζ * exp x - 1 - (ζ - 1) = ζ * (exp x - 1) by ring,
        norm_div, norm_mul, hζ.norm_sub_one hp hn, hζ.norm, norm_exp_sub_one_eq hp hx,
        one_mul, div_one]
      exact hsmall
    have h := hχ _ hc
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hne)] at h
    exact h

theorem TameRootCharacter.add_one (hχ : TameRootCharacter χ) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hζ : PrimeToRoot p ζ) (hx : x ∈ rootExpDisk p E) :
    χ (ζ * exp x + 1) = χ (-rootDifference (-ζ) x) := by
  rw [show ζ * exp x + 1 = -1 * (-ζ * exp x - 1) by ring,
    show -rootDifference (-ζ) x = -1 * rootDifference (-ζ) x by ring, map_mul, map_mul,
    hχ.sub_one hp (hζ.neg ho) hx]

namespace RootFactor

variable (r : RootFactor E)

/-- The orbit contributes a linear factor when one of its differences vanishes
at the prime-to-`p` part. -/
def active (ζ : E) : Prop :=
  match r.kind with
  | .ordinary => ζ = 1
  | .squared => ζ = 1 ∨ ζ = -1
  | .doubled => ζ = -1
  | .omitted => False

open scoped Classical in
/-- Character evaluated on the linear variable with denominator `b` for
an active orbit. The scaling of the root differential is absorbed into `b`. -/
def linear (ζ : E) (b : Eˣ) (x : E) : ℂ := if r.active ζ then r.χ (x / b.val) else 1

/-- Replace each vanishing difference by its first-order term and each
nonvanishing one by its value at the semisimple part. -/
def leading (ζ x : E) : ℂ :=
  match r.kind with
  | .ordinary => r.χ (rootDifference ζ x / r.a.val)
  | .squared => r.χ (rootDifference ζ x * (-rootDifference (-ζ) x) / r.a.val)
  | .doubled => r.χ (-rootDifference (-ζ) x / 2)
  | .omitted => 1

theorem corrected_eq_leading (hχ : TameRootCharacter r.χ) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hζ : PrimeToRoot p ζ) (hx : x ∈ rootExpDisk p E) :
    r.corrected (ζ * exp x) = r.leading ζ x := by
  have hm := hχ.sub_one hp hζ hx
  have hplus := hχ.add_one hp ho hζ hx
  unfold corrected argument leading
  cases r.kind <;> simp [show (ζ * exp x) ^ 2 - 1 = (ζ * exp x - 1) * (ζ * exp x + 1) by ring,
    map_mul, map_div₀, hm, hplus, -mul_neg]

theorem corrected_doubled_at_one (h : r.kind = .doubled) (hχ : TameRootCharacter r.χ)
    (hp : ‖(p : E)‖ < 1) (ho : 2 < p) (hx : x ∈ rootExpDisk p E) :
    r.corrected (exp x) = 1 := by
  classical
  have ht : PrimeToRoot p (1 : E) := ⟨1, hp'.out.not_dvd_one, one_pow _⟩
  rw [← one_mul (exp x), r.corrected_eq_leading hχ hp ho ht hx]
  simp [leading, h, rootDifference, show (-1 : E) ≠ 1 by norm_num,
    show -((-1 : E) - 1) = 2 by ring]

omit [CharZero E] [IsUltrametricDist E] [CompleteSpace E] in
theorem rootDifference_ne_zero (ζ : E) (b : Eˣ) : rootDifference ζ b ≠ 0 := by
  classical
  unfold rootDifference
  split
  · exact b.ne_zero
  · exact sub_ne_zero.mpr ‹ζ ≠ 1›

omit [IsUltrametricDist E] [CompleteSpace E] in
theorem leading_ne_zero (ζ : E) (b : Eˣ) : r.leading ζ b ≠ 0 := by
  unfold leading
  cases r.kind <;> simp [rootDifference_ne_zero]

omit [IsUltrametricDist E] [CompleteSpace E] in
theorem leading_factor (ζ x : E) (b : Eˣ) :
    r.leading ζ x = r.leading ζ b * r.linear ζ b x := by
  classical
  unfold leading linear active rootDifference
  have hne : (-1 : E) ≠ 1 := by norm_num
  have hb : r.χ (b : E) ≠ 0 := by simp
  have ha : r.χ (r.a : E) ≠ 0 := by simp
  have htwo : r.χ 2 ≠ 0 := by simp
  have hneg (z : E) : r.χ (-z) = r.χ (-1) * r.χ z := by rw [← map_mul, neg_one_mul]
  by_cases h : ζ = 1
  · subst ζ
    cases r.kind <;> simp [hne, hne.symm, map_div₀, map_mul]
    field_simp
  by_cases hn : ζ = -1
  · subst ζ
    cases r.kind <;> simp [hne, map_div₀, map_mul, -mul_neg, hneg x, hneg b] <;> field_simp
  cases r.kind <;> simp [h, hn, neg_eq_iff_eq_neg]

theorem corrected_factor (hχ : TameRootCharacter r.χ) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hζ : PrimeToRoot p ζ) (hx : x ∈ rootExpDisk p E) (b : Eˣ) :
    r.corrected (ζ * exp x) = r.leading ζ b * r.linear ζ b x := by
  rw [r.corrected_eq_leading hχ hp ho hζ hx, r.leading_factor ζ x b]

omit [CompleteSpace E] in
theorem norm_rootDifference (hp : ‖(p : E)‖ < 1) (hζ : PrimeToRoot p ζ)
    (hx : ‖x‖ = 1) : ‖rootDifference ζ x‖ = 1 := by
  classical
  unfold rootDifference
  split
  · exact hx
  · exact hζ.norm_sub_one hp ‹ζ ≠ 1›

omit [CompleteSpace E] in
theorem leading_eq_one (hχ : ∀ z : E, ‖z‖ = 1 → r.χ z = 1) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hζ : PrimeToRoot p ζ) (ha : ‖(r.a : E)‖ = 1) (hb : ‖x‖ = 1) :
    r.leading ζ x = 1 := by
  have ht : ‖(2 : E)‖ = 1 := by
    simpa using norm_natCast_eq_one_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have hm := norm_rootDifference hp hζ hb
  have hplus := norm_rootDifference hp (hζ.neg ho) hb
  unfold leading
  cases r.kind
  · exact hχ _ (by rw [norm_div, hm, ha, div_one])
  · exact hχ _ (by rw [norm_div, norm_mul, norm_neg, hm, hplus, ha, mul_one, div_one])
  · exact hχ _ (by rw [norm_div, norm_neg, hplus, ht, div_one])
  · rfl

end RootFactor

section Product
variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, NormedField (K i)]
  [∀ i, CharZero (K i)] (r : ∀ i, RootFactor (K i)) (s : ∀ i, K i) (b : ∀ i, (K i)ˣ)

/-- The constant contributed by the explicit factors for fixed torus data. -/
def rootConstant : ℂˣ :=
  Units.mk0 (∏ i, (r i).leading (s i) (b i))
    (Finset.prod_ne_zero_iff.mpr fun i _ => (r i).leading_ne_zero _ _)

/-- Linear factors on the active orbits for fixed torus data. -/
def rootLinearProduct (d : ∀ i, K i) : ℂ := ∏ i, (r i).linear (s i) (b i) (d i)

variable [∀ i, IsUltrametricDist (K i)]

theorem rootConstant_eq_one (hχ : ∀ i (z : K i), ‖z‖ = 1 → (r i).χ z = 1)
    (hp : ∀ i, ‖(p : K i)‖ < 1) (ho : 2 < p) (hs : ∀ i, PrimeToRoot p (s i))
    (ha : ∀ i, ‖((r i).a : K i)‖ = 1) (hb : ∀ i, ‖(b i : K i)‖ = 1) :
    rootConstant r s b = 1 := by
  apply Units.ext
  exact Finset.prod_eq_one fun i _ => (r i).leading_eq_one (hχ i) (hp i) ho (hs i) (ha i) (hb i)

variable [∀ i, CompleteSpace (K i)]

theorem correctedDeltaII_factor (d : ∀ i, K i) (hχ : ∀ i, TameRootCharacter (r i).χ)
    (hp : ∀ i, ‖(p : K i)‖ < 1) (ho : 2 < p) (hs : ∀ i, PrimeToRoot p (s i))
    (hd : ∀ i, d i ∈ rootExpDisk p (K i)) :
    correctedDeltaII r (fun i => s i * exp (d i)) =
      (rootConstant r s b : ℂ) * rootLinearProduct r s b d := by
  change (∏ i, (r i).corrected (s i * exp (d i))) =
    (∏ i, (r i).leading (s i) (b i)) * ∏ i, (r i).linear (s i) (b i) (d i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (r i).corrected_factor (hχ i) (hp i) ho (hs i) (hd i) (b i)

end Product
end Langlands.Endoscopy.Weighted
