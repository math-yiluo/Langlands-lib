import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleNegative
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveExtraction

/-! # Paired cancellation with positive single sums -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open HarmonicAnalysis
open scoped Classical

variable {I G H : Type} [TopologicalSpace G] [TopologicalSpace H]

/-- Paired cancellation with a positive real common multiplier on the
restricted single sums. The double sum has the opposite multiplier. -/
def HasKPPositivePairedTrace (U : Set G) (L : Set H) (p : Distribution G) (q : Distribution H)
    (χ : I → Distribution G) (ψ : I → Distribution H) (B W D : Set I) : Prop :=
  HasKPPairedTrace U L p q χ ψ B W D ∧
    ∃ c : ℝ, 0 < c ∧ HasKPPairedScalar U L p q χ ψ B W D (c : ℂ)

variable {U : Set G} {L : Set H} {p : Distribution G} {q : Distribution H}
    {χ : I → Distribution G} {ψ : I → Distribution H} {B W D : Set I}

namespace HasKPPositivePairedTrace

/-- One detecting test on one side determines the sign on both sides. -/
theorem of_scale (h : HasKPPairedTrace U L p q χ ψ B W D)
    {y : SchwartzBruhat G} (hy : Function.support y ⊆ U) (hp : p y ≠ 0)
    (he : IsKPPositiveScale (p y) (∑' i, B.indicator (fun j => χ j y) i)) :
    HasKPPositivePairedTrace U L p q χ ψ B W D := by
  obtain ⟨c,_,hc⟩ := h.common_scalar
  obtain ⟨s,hs,he⟩ := he
  have eq : c = (s : ℂ) := mul_right_cancel₀ hp (((hc.1 y hy).tsum_eq).symm.trans he)
  exact ⟨h,s,hs,eq ▸ hc⟩

/-- An integral span at the first place makes the positive multiplier rational. -/
theorem rational_scalar {i : I} (h : HasKPPositivePairedTrace U L (χ i) q χ ψ B W D)
    (hu : HasKPIntegralSpan U χ) :
    ∃ c : ℚ, 0 < c ∧ HasKPPairedScalar U L (χ i) q χ ψ B W D (c : ℂ) := by
  obtain ⟨c,_,hc⟩ := h.1.rational_scalar hu
  obtain ⟨s,hs,he⟩ := h.2
  obtain ⟨φ,⟨⟨y,hy,hp⟩,_⟩,_⟩ := h.1.2
  have eq : (c : ℂ) = (s : ℂ) := mul_right_cancel₀ hp ((hc.1 y hy).unique (he.1 y hy))
  have hr := congrArg Complex.re eq
  rw [Complex.ratCast_re,Complex.ofReal_re] at hr
  refine ⟨c,?_,hc⟩
  rw [← hr] at hs
  exact_mod_cast hs

private theorem positive_term {f : I → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (he : HasSum (B.indicator f) ((s : ℂ) * z)) : ∃ i ∈ B, 0 < (f i / z).re := by
  have hr := Complex.hasSum_re (he.mul_right z⁻¹)
  rw [mul_assoc,mul_inv_cancel₀ hz,mul_one,Complex.ofReal_re] at hr
  by_contra! hn
  refine hs.not_ge (hasSum_le (fun k => ?_) hr hasSum_zero)
  by_cases hk : k ∈ B
  · simpa [hk,div_eq_mul_inv] using hn k hk
  simp [hk]

/-- Positive real projections in both single sums, for arbitrary detecting tests. -/
theorem singles (h : HasKPPositivePairedTrace U L p q χ ψ B W D)
    {y : SchwartzBruhat G} (hy : Function.support y ⊆ U) (hp : p y ≠ 0)
    {t : SchwartzBruhat H} (ht : Function.support t ⊆ L) (hq : q t ≠ 0) :
    (∃ i ∈ B, 0 < (χ i y / p y).re) ∧ ∃ j ∈ W, 0 < (ψ j t / q t).re := by
  obtain ⟨s,hs,he⟩ := h.2
  exact ⟨positive_term hs hp (he.1 y hy),positive_term hs hq (he.2.1 t ht)⟩

/-- For the same tests, three double indices have respective signs `(-,+)`,
`(+,-)` and `(-,-)`. Their shared distributions record which opposite
character was preserved at each application of separation. -/
theorem three_doubles (h : HasKPPositivePairedTrace U L p q χ ψ B W D)
    (hs : HasKPTraceSeparation χ) (hs' : HasKPTraceSeparation ψ)
    {y : SchwartzBruhat G} (hy : Function.support y ⊆ U) (hp : p y ≠ 0)
    {t : SchwartzBruhat H} (ht : Function.support t ⊆ L) (hq : q t ≠ 0) :
    ∃ i ∈ B, ∃ j ∈ W, ∃ k ∈ D, ∃ l ∈ D, ∃ m ∈ D,
      0 < (χ i y / p y).re ∧ 0 < (ψ j t / q t).re ∧
      ψ k = ψ j ∧ χ l = χ i ∧ χ m = χ k ∧
      (χ k y / p y).re < 0 ∧ 0 < (ψ k t / q t).re ∧
      0 < (χ l y / p y).re ∧ (ψ l t / q t).re < 0 ∧
      (χ m y / p y).re < 0 ∧ (ψ m t / q t).re < 0 := by
  obtain ⟨⟨i,hi,hpi⟩,j,hj,hqj⟩ := h.singles hy hp ht hq
  have hi' : χ i ≠ 0 := by intro e; simp [e] at hpi
  have hj' : ψ j ≠ 0 := by intro e; simp [e] at hqj
  obtain ⟨k,hk,ek,hpk⟩ := h.1.1.negative_in_class hs' hy hp j hj' (Or.inl hj)
  obtain ⟨l,hl,el,hql⟩ := h.1.2.negative_in_class hs ht hq i hi' (Or.inl hi)
  have hk' : χ k ≠ 0 := by intro e; simp [e] at hpk
  have hqk : 0 < (ψ k t / q t).re := ek.symm ▸ hqj
  obtain ⟨m,hm,em,hqm⟩ := h.1.2.negative_in_class hs ht hq k hk' (Or.inr ⟨hk,hqk⟩)
  exact ⟨i,hi,j,hj,k,hk,l,hl,m,hm,hpi,hqj,ek,el,em,hpk,hqk,el.symm ▸ hpi,hql,em.symm ▸ hpk,hqm⟩

end HasKPPositivePairedTrace
end Langlands.KazhdanPatterson
