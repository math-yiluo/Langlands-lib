import Langlands.Algebra.NumberFieldSumSqStatement
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real embeddings detect sums of squares in a number field -/

universe u

set_option autoImplicit false

namespace Langlands

variable {F : Type u} [Field F]

/-- Adjoining the negative of a missing element preserves properness. -/
private theorem extend_negative (P : RingPreordering F) (x : F) (hx : x ∉ P) :
    ∃ Q : RingPreordering F, P ≤ Q ∧ -x ∈ Q := by
  let S : Set F := {t | ∃ a ∈ P, ∃ b ∈ P, t = a - b*x}
  have sub : ∀ {t}, t ∈ P → t ∈ S := fun {t} ht => ⟨t, ht, 0, zero_mem P, by simp⟩
  have sq (t : F) : t*t ∈ P := P.mem_of_isSquare ⟨t, rfl⟩
  have add : ∀ {s t}, s ∈ S → t ∈ S → s + t ∈ S := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, add_mem ha hc, _, add_mem hb hd, by ring⟩
  have mul : ∀ {s t}, s ∈ S → t ∈ S → s * t ∈ S := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) (sq x)),
      _, add_mem (mul_mem ha hd) (mul_mem hb hc), by ring⟩
  have neg : -1 ∉ S := by
    rintro ⟨a, ha, b, hb, h⟩
    have hb' : b ≠ 0 := by
      rintro rfl
      simp only [zero_mul, sub_zero] at h
      exact P.neg_one_notMem (h.symm ▸ ha)
    have he : x = (1+a)*b⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hb', mul_comm]
      calc
        _ = a - (a - b*x) := by ring
        _ = _ := by rw [← h]; ring
    exact hx (he.symm ▸ mul_mem (add_mem (one_mem P) ha) (RingPreordering.inv_mem hb))
  exact ⟨RingPreordering.mk' S add mul (fun t => sub (sq t)) neg,
    fun _ ht => sub ht, 0, zero_mem P, 1, one_mem P, by simp⟩

private theorem maximize (P : RingPreordering F) :
    ∃ Q : RingPreordering F, P ≤ Q ∧ IsMax Q := by
  apply zorn_le_nonempty_Ici₀ P _ P le_rfl
  intro c _ hc Q hQ
  let S : Set F := {x | ∃ R ∈ c, x ∈ R}
  have pair {x y : F} (hx : x ∈ S) (hy : y ∈ S) : ∃ R ∈ c, x ∈ R ∧ y ∈ R := by
    obtain ⟨R, hR, h⟩ := hx
    obtain ⟨T, hT, g⟩ := hy
    obtain ⟨U, hU, hRU, hTU⟩ := hc.directedOn R hR T hT
    exact ⟨U, hU, hRU h, hTU g⟩
  refine ⟨RingPreordering.mk' S ?_ ?_ ?_ ?_, fun R hR x hx => ⟨R, hR, hx⟩⟩
  · intro x y hx hy
    obtain ⟨R, hR, h, g⟩ := pair hx hy
    exact ⟨R, hR, add_mem h g⟩
  · intro x y hx hy
    obtain ⟨R, hR, h, g⟩ := pair hx hy
    exact ⟨R, hR, mul_mem h g⟩
  · exact fun x => ⟨Q, hQ, Q.mem_of_isSquare ⟨x, rfl⟩⟩
  · rintro ⟨R, _, h⟩
    exact R.neg_one_notMem h

variable [NumberField F]

/-- The subalgebra of elements bounded by rational numbers contains the inverse of
any element with absolute value greater than one, hence the element itself. -/
private theorem ordered_arch [LinearOrder F] [IsStrictOrderedRing F] : Archimedean F := by
  let B : Subalgebra ℚ F :=
    { carrier := {x | ∃ q : ℚ, |x| ≤ (q : F)}
      add_mem' := by
        rintro x y ⟨q,hq⟩ ⟨r,hr⟩
        exact ⟨q+r, by rw [Rat.cast_add]; exact (abs_add_le x y).trans (add_le_add hq hr)⟩
      mul_mem' := by
        rintro x y ⟨q,hq⟩ ⟨r,hr⟩
        refine ⟨q*r, ?_⟩
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul hq hr (abs_nonneg _) ((abs_nonneg _).trans hq)
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      algebraMap_mem' := fun q => ⟨|q|, by simp⟩ }
  apply archimedean_iff_rat_le.mpr
  intro x
  have hx : x ∈ B := by
    rcases le_total |x| 1 with h|h
    · exact ⟨1, by simpa using h⟩
    · apply (Algebra.IsIntegral.isIntegral (R := ℚ) x).mem_of_inv_mem
      exact ⟨1, by rw [Rat.cast_one, abs_inv]; exact inv_le_one_of_one_le₀ h⟩
  obtain ⟨q,hq⟩ := hx
  exact ⟨q, (le_abs_self x).trans hq⟩

theorem numberFieldSumSq : NumberFieldSumSqStatement.{u} := by
  classical
  intro F _ _ x h
  by_contra hn
  have hneg : ¬ IsSumSq (-1 : F) := by
    intro hns
    apply hn
    have he : x = (x/2 + 1/2)*(x/2 + 1/2) + (-1)*((x/2 - 1/2)*(x/2 - 1/2)) := by ring
    rw [he]
    exact (IsSumSq.mul_self _).add (hns.mul (.mul_self _))
  let P : RingPreordering F :=
    { toSubsemiring := Subsemiring.sumSq F
      mem_of_isSquare' := fun h => Subsemiring.mem_sumSq.mpr h.isSumSq
      neg_one_notMem' := fun ht => hneg (Subsemiring.mem_sumSq.mp ht) }
  obtain ⟨Q, _, hx⟩ := extend_negative P x (fun ht => hn (Subsemiring.mem_sumSq.mp ht))
  obtain ⟨R, hQR, hmax⟩ := maximize Q
  let C : RingCone F :=
    { toSubsemiring := R.toSubsemiring
      eq_zero_of_mem_of_neg_mem' := fun ha hb => RingPreordering.eq_zero_of_mem_of_neg_mem
        (P := R) ha hb }
  have : HasMemOrNegMem C := by
    constructor
    intro a
    by_cases ha : a ∈ R
    · exact .inl ha
    obtain ⟨T, hT, ht⟩ := extend_negative R a ha
    exact .inr (hmax hT ht)
  let : LinearOrder F := .mkOfAddGroupCone C
  have : IsOrderedRing F := .mkOfCone C
  have : Archimedean F := ordered_arch
  obtain ⟨σ⟩ := Real.nonemptyOrderRingHom F
  have hx' : x ≤ 0 := by
    change 0 - x ∈ C
    rw [zero_sub]
    exact hQR hx
  have hσ : σ x ≤ σ 0 := OrderHomClass.mono σ hx'
  rw [map_zero] at hσ
  exact (h σ.toRingHom).not_ge hσ

end Langlands
