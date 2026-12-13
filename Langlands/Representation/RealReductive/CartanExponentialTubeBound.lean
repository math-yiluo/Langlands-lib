import Langlands.Representation.RealReductive.CartanExponentialGermBound
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exponential sums off the singular hyperplanes in Cartan coordinates -/

noncomputable section

set_option autoImplicit false

open Filter Set Metric
open scoped Classical Topology Pointwise Real

namespace Langlands.RealReductive

/-- The four open half-planes whose union is the complement of `w`. -/
def cartanWallHalfPlane (w : ℂ) : Bool × Bool → Set ℂ
  | (false, false) => {z | z.re < w.re}
  | (false, true) => {z | w.re < z.re}
  | (true, false) => {z | z.im < w.im}
  | (true, true) => {z | w.im < z.im}

theorem convex_cartanWallHalfPlane (w : ℂ) (s : Bool × Bool) :
    Convex ℝ (cartanWallHalfPlane w s) := by
  rcases s with ⟨_ | _, _ | _⟩
  · exact convex_halfSpace_re_lt _
  · exact convex_halfSpace_re_gt _
  · exact convex_halfSpace_im_lt _
  · exact convex_halfSpace_im_gt _

theorem exists_mem_cartanWallHalfPlane_iff (z w : ℂ) :
    (∃ s, z ∈ cartanWallHalfPlane w s) ↔ z ≠ w := by
  constructor
  · rintro ⟨⟨_ | _, _ | _⟩, h⟩ rfl <;> simp [cartanWallHalfPlane] at h
  · intro hn
    rcases lt_trichotomy z.re w.re with h | h | h
    · exact ⟨(false, false), h⟩
    · rcases lt_or_gt_of_ne (show z.im ≠ w.im from fun e => hn (Complex.ext h e)) with hi | hi
      · exact ⟨(true, false), hi⟩
      · exact ⟨(true, true), hi⟩
    · exact ⟨(false, true), h⟩

variable {I J V : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform width in the bounded coordinates suffices even for unbounded real shifts. -/
theorem exists_radius_cartan_exp_eq_iff (α : I → V →ₗ[ℝ] ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall (0 : V) r, ∀ d : V, ∀ i,
      (α i d).im = 0 → ∀ a : ℂ, a ≠ 0 →
        (Complex.exp (α i (y + d)) = a ↔ α i (y + d) = Complex.log a) := by
  have h : ∀ᶠ y in 𝓝 (0 : V), ∀ i, (α i y).im ∈ Ioo (-π) π := by
    refine eventually_all.mpr fun i => ?_
    have hc := Complex.continuous_im.comp (α i).continuous_of_finiteDimensional
    exact hc.continuousAt.eventually (Ioo_mem_nhds (by simpa using neg_neg_of_pos Real.pi_pos)
      (by simpa using Real.pi_pos))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨r, hr, fun y hy d i hd a ha => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have him : (α i (y + d)).im ∈ Ioo (-π) π := by
      rw [map_add, Complex.add_im, hd, add_zero]
      exact hs hy i
    rw [← he, Complex.log_exp him.1 him.2.le]
  · rw [he, Complex.exp_log ha]

/-- A common bound in a tube, allowing all regular components and arbitrary
nonzero excluded values. Only the shifts in `D` need real root values. -/
theorem exists_bound_of_cartanExponentialTube
    (α : I → V →ₗ[ℝ] ℂ) (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (L : J → V →ₗ[ℝ] ℂ) (f : V → ℂ) {U D : Set V}
    (hU : Convex ℝ U) (hD : Convex ℝ D) (him : ∀ d ∈ D, ∀ i, (α i d).im = 0)
    (hloc : ∀ y ∈ U, ∀ d ∈ D, (∀ i, Complex.exp (α i (y + d)) ≠ a i) →
      ∃ c, f =ᶠ[𝓝 (y + d)] schmidCartanWallExpansion L c ∧
        ∀ j, c j ≠ 0 → (L j d).re ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ‖y‖ ≤ r → ∀ d ∈ D,
      (∀ i, Complex.exp (α i (y + d)) ≠ a i) → ‖f (y + d)‖ ≤ C := by
  obtain ⟨r, hr, he⟩ := exists_radius_cartan_exp_eq_iff α
  let K := closedBall (0 : V) r
  let S (s : I → Bool × Bool) := ((U ∩ K) + D) ∩
    ⋂ i, (α i) ⁻¹' cartanWallHalfPlane (Complex.log (a i)) (s i)
  have hb (s : I → Bool × Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S s, ‖f x‖ ≤ C := by
    have hc : Convex ℝ (S s) := ((hU.inter (convex_closedBall _ _)).add hD).inter
      (convex_iInter fun i => (convex_cartanWallHalfPlane _ _).linear_preimage _)
    apply exists_bound_of_cartanExponentialGerms L f hc.isPreconnected (isCompact_closedBall 0 r)
    rintro x ⟨⟨y, ⟨hy, hyK⟩, d, hd, rfl⟩, hx⟩
    obtain ⟨c, hcg, hcs⟩ := hloc y hy d hd fun i => by
      rw [Ne, he y hyK d i (him d hd i) _ (ha i)]
      exact (exists_mem_cartanWallHalfPlane_iff _ _).mp ⟨s i, mem_iInter.mp hx i⟩
    refine ⟨c, y, hyK, hcg, fun j hj => ?_⟩
    rw [map_add, Complex.add_re]
    exact add_le_of_nonpos_right (hcs j hj)
  choose C hC hbound using hb
  refine ⟨r, hr, ∑ s, C s, Finset.sum_nonneg fun s _ => hC s, fun y hy hyr d hd hreg => ?_⟩
  have hyK : y ∈ K := mem_closedBall_zero_iff.mpr hyr
  have hm (i : I) : ∃ b, α i (y + d) ∈ cartanWallHalfPlane (Complex.log (a i)) b := by
    rw [exists_mem_cartanWallHalfPlane_iff, Ne, ← he y hyK d i (him d hd i) _ (ha i)]
    exact hreg i
  choose s hs using hm
  exact (hbound s _ ⟨⟨y, ⟨hy, hyK⟩, d, hd, rfl⟩, mem_iInter.mpr hs⟩).trans
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ s))

end Langlands.RealReductive
