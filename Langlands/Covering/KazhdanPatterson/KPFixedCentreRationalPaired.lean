import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralSpan
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePairedTrace

/-! # Arithmetic consequences of paired trace cancellation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson
open HarmonicAnalysis Finset
open scoped Classical

variable {G H I : Type} [TopologicalSpace G] [TopologicalSpace H]
    {U : Set G} {L : Set H} {χ : I → Distribution G} {ψ : I → Distribution H}
    {B W D : Set I} {i j : I}

/-- The trace vector of a supported test with integer entries and positive
value in the designated coordinate. -/
def IsKPIntegralProbe (U : Set G) (χ : I → Distribution G) (j : I) (x : I → ℤ) : Prop :=
  0 < x j ∧ ∃ y : SchwartzBruhat G, Function.support y ⊆ U ∧ ∀ k, χ k y = x k

/-- Orient an integral detecting test by changing its sign if necessary. -/
theorem HasKPIntegralSpan.probe (h : HasKPIntegralSpan U χ)
    (hd : ∃ y : SchwartzBruhat G, Function.support y ⊆ U ∧ χ j y ≠ 0) :
    ∃ x, IsKPIntegralProbe U χ j x := by
  obtain ⟨y,hy,hi,hne⟩ := h.detect hd
  choose x hx using hi
  have h0 : x j ≠ 0 := by simpa [hx] using hne
  rcases lt_or_gt_of_ne h0 with hn | hp
  · refine ⟨fun k => -x k,neg_pos.mpr hn,-y,?_,fun k => by simp [hx]⟩
    exact (SchwartzBruhat.supportedIn U).neg_mem (show y ∈ SchwartzBruhat.supportedIn U from hy)
  exact ⟨x,hp,y,hy,hx⟩

private theorem integer_sum {S : Set I} {f : I → ℂ} {a : ℂ}
    (hf : (Function.support (S.indicator f)).Finite) (hs : HasSum (S.indicator f) a)
    (x : I → ℤ) (hx : ∀ k, f k = x k) :
    ∃ s : Finset I, (∀ k, k ∈ s ↔ k ∈ S ∧ x k ≠ 0) ∧ ((∑ k ∈ s, x k : ℤ) : ℂ) = a := by
  let s := hf.toFinset
  have hm (k : I) : k ∈ s ↔ k ∈ S ∧ x k ≠ 0 := by
    by_cases hk : k ∈ S <;> simp [s,Function.mem_support,hk,hx]
  refine ⟨s,hm,?_⟩
  have hh : HasSum (S.indicator f) (∑ k ∈ s, S.indicator f k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      by_contra h
      exact hk (hf.mem_toFinset.mpr h)
  rw [Int.cast_sum,← hh.unique hs]
  exact sum_congr rfl fun k hk => ((Set.indicator_of_mem ((hm k).mp hk).1 f).trans (hx k)).symm

/-- The common scalar on both restricted single sums and the mixed sum. -/
def HasKPPairedScalar (U : Set G) (L : Set H) (p : Distribution G) (q : Distribution H)
    (χ : I → Distribution G) (ψ : I → Distribution H) (B W D : Set I) (c : ℂ) : Prop :=
  (∀ y : SchwartzBruhat G, Function.support y ⊆ U → HasSum (B.indicator (fun k => χ k y)) (c * p y)) ∧
  (∀ t : SchwartzBruhat H, Function.support t ⊆ L → HasSum (W.indicator (fun k => ψ k t)) (c * q t)) ∧
  ∀ y : SchwartzBruhat G, Function.support y ⊆ U → ∀ t : SchwartzBruhat H, Function.support t ⊆ L →
    HasSum (D.indicator (fun k => χ k y * ψ k t)) (-(c * p y * q t))

/-- Simultaneous integrality at just one of the two places forces the
common nonzero scalar to be rational. -/
theorem HasKPPairedTrace.rational_scalar {q : Distribution H}
    (h : HasKPPairedTrace U L (χ j) q χ ψ B W D) (hu : HasKPIntegralSpan U χ) :
    ∃ c : ℚ, c ≠ 0 ∧ HasKPPairedScalar U L (χ j) q χ ψ B W D (c : ℂ) := by
  obtain ⟨c,hc,he⟩ := h.common_scalar
  obtain ⟨φ,hφ,hf⟩ := h.2
  obtain ⟨x,hx,y,hy,hyx⟩ := hu.probe hφ.1
  obtain ⟨s,_,hs⟩ := integer_sum (hf y).1 (he.1 y hy) x hyx
  let r := (∑ k ∈ s, x k : ℤ) / (x j : ℚ)
  have hr : (r : ℂ) = c := by
    unfold r
    push_cast
    rw [div_eq_iff (by exact_mod_cast hx.ne' : (x j : ℂ) ≠ 0),← hyx]
    simpa only [Int.cast_sum] using hs
  refine ⟨r,fun h0 => hc (hr.symm.trans (by simp [h0])),?_⟩
  rw [hr]
  exact he

/-- At an arbitrary opposite test with nonnegative integral trace vector
`d`, the sum of the absolute weighted negative entries on `D` bounds each
finite partial sum on `W` multiplied by the target entry. Only finitely many
negative entries on `D` have nonzero weight. -/
theorem HasKPMixedCancellation.negative_bound {q : Distribution H}
    (h : HasKPMixedCancellation U L (χ j) q χ ψ W D)
    {x : I → ℤ} (hx : IsKPIntegralProbe U χ j x)
    (t : SchwartzBruhat H) (d : I → ℕ) (hd : ∀ k, ψ k t = d k) :
    ∃ s : Finset I, (∀ k, k ∈ s ↔ k ∈ D ∧ x k < 0 ∧ 0 < d k) ∧
      ∀ l : Finset I, (∀ k ∈ l, k ∈ W) → x j * (∑ k ∈ l, (d k : ℤ)) ≤ ∑ k ∈ s, -x k * d k := by
  obtain ⟨hp,y,hy,hyx⟩ := hx
  obtain ⟨φ,_,hf⟩ := h
  obtain ⟨hw,hs,hdbl⟩ := hf t
  obtain ⟨hD,hT⟩ := hdbl y hy
  obtain ⟨w,hw',he⟩ := integer_sum hw hs (fun k => (d k : ℤ)) (by simp [hd])
  obtain ⟨u,hu,ht⟩ := integer_sum hD hT (fun k => x k * d k) (by simp [hd,hyx])
  rw [hyx,← he] at ht
  have hsum : (∑ k ∈ u, -x k * (d k : ℤ)) = x j * ∑ k ∈ w, (d k : ℤ) := by
    simp only [neg_mul,sum_neg_distrib,neg_eq_iff_eq_neg]
    exact_mod_cast ht
  let s := u.filter (fun k => x k < 0)
  refine ⟨s,?_,?_⟩
  · intro k
    unfold s
    rw [mem_filter, hu]
    constructor
    · rintro ⟨⟨hk,hne⟩,hlt⟩
      exact ⟨hk,hlt,Nat.pos_of_ne_zero (fun heq => hne (by simp [heq]))⟩
    · rintro ⟨hk,hlt,hpos⟩
      exact ⟨⟨hk,mul_ne_zero hlt.ne (Nat.cast_ne_zero.mpr hpos.ne')⟩,hlt⟩
  intro l hl
  have hle : (∑ k ∈ l, (d k : ℤ)) ≤ ∑ k ∈ w, (d k : ℤ) := by
    rw [← sum_filter_of_ne (p := fun k => (d k : ℤ) ≠ 0) (fun k _ h => h)]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => (hw' k).mpr
      ⟨hl k (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩) (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left hle hp.le).trans ?_
  rw [← hsum]
  refine sum_le_sum_of_subset_of_nonpos (filter_subset _ _) fun k hk hks => ?_
  have h0 : 0 ≤ x k := le_of_not_gt (fun hneg => hks (mem_filter.mpr ⟨hk,hneg⟩))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by positivity)

end Langlands.KazhdanPatterson
