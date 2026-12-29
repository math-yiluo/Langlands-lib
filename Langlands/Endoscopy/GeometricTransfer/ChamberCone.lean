import Langlands.Endoscopy.GeometricTransfer.ChamberHalfSpace
import Langlands.Endoscopy.GeometricTransfer.ChamberWalls
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth extension from open polyhedral cones -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} {f : V → F}

namespace ChamberExtension

def cone (L : ι → V →L[ℝ] ℝ) (s : Finset ι) : Set V := {x | ∀ i ∈ s, 0 < L i x}

variable (L : ι → V →L[ℝ] ℝ)

theorem cone_open (s : Finset ι) : IsOpen (cone L s) := by
  simp only [cone, ofPred_forall]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (L i).continuous

theorem cone_convex (s : Finset ι) : Convex ℝ (cone L s) := by
  simp only [cone, ofPred_forall]
  exact convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_gt (L i).toLinearMap.isLinear 0

variable [FiniteDimensional ℝ V] [CompleteSpace F]

/-- A common strict solution supplies an inward vector for every inequality. -/
theorem extend_cone (s : Finset ι) (hs : (cone L s).Nonempty) (h : BoundedSmooth (cone L s) f) :
    ∃ g, BoundedSmooth univ g ∧ EqOn g f (cone L s) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : cone L ∅ = univ := by ext; simp [cone]
    rw [he] at h
    exact ⟨f, h, fun _ _ => rfl⟩
  | @insert i s _ ih =>
    obtain ⟨v, hv⟩ := hs
    have hi : 0 < L i v := hv i (Finset.mem_insert_self _ _)
    have hv' : v ∈ cone L s := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    let S : Slice V := {
      U := cone L s
      op := cone_open L s
      convex := cone_convex L s
      ℓ := L i
      v := (L i v)⁻¹ • v
      unit := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi.ne']
      stable := by
        intro x hx t ht j hj
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (hx j hj) (mul_nonneg ht (mul_nonneg
          (inv_nonneg.mpr hi.le) (hv' j hj).le)) }
    have he : cone L (insert i s) = S.pos := by
      ext x
      simp [Slice.pos, S, cone, and_comm]
    rw [he] at h ⊢
    let D := Extrapolation.weights.operators F
    obtain ⟨g, hg, heq⟩ := ih ⟨v, hv'⟩ (S.boundedSmooth D h)
    exact ⟨g, hg, fun x hx => (heq hx.1).trans (S.agrees D h hx)⟩

omit [CompleteSpace F] in
private theorem cutoff {s U : Set V} (hs : IsOpen s) (hu : IsOpen U) (h0 : (0 : V) ∈ U)
    (h : BoundedSmooth (s ∩ U) f) :
    ∃ g, BoundedSmooth s g ∧ g =ᶠ[𝓝 (0 : V)] f := by
  obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds h0)
  let b : ContDiffBump (0 : V) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g : V → F := fun x => b x • f x
  have hb : ContDiff ℝ ∞ (b : V → ℝ) := b.contDiff
  have hoff : ∀ x, x ∉ closedBall (0 : V) r → g =ᶠ[𝓝 x] (0 : V → F) := by
    intro x hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have he : r < dist y 0 := lt_of_not_ge hy
    simp [g, b.zero_of_le_dist he.le]
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases ht : x ∈ closedBall (0 : V) r
    · exact (hb.contDiffOn.smul h.smooth).contDiffAt
        ((hs.inter hu).mem_nhds ⟨hx, hru ht⟩) |>.contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hoff x ht)).contDiffWithinAt
  · have hb' : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ closedBall (0 : V) r,
        ‖iteratedFDeriv ℝ i (b : V → ℝ) x‖ ≤ C := fun i =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        (hb.continuous_iteratedFDeriv (by simp)).continuousOn
    choose C hC using hb'
    choose M hM using h.bound
    intro n
    refine ⟨max 0 (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * M (n-i)), fun x hx => ?_⟩
    by_cases ht : x ∈ closedBall (0 : V) r
    · have hx' : x ∈ s ∩ U := ⟨hx, hru ht⟩
      have he := norm_iteratedFDerivWithin_smul_le hb.contDiffOn h.smooth
        (hs.inter hu).uniqueDiffOn hx' (n := n) (by simp)
      simp only [iteratedFDerivWithin_of_isOpen _ (hs.inter hu) hx'] at he
      refine he.trans (le_max_of_le_right (Finset.sum_le_sum fun i _ => ?_))
      have : 0 ≤ C i := (norm_nonneg _).trans (hC i x ht)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hC i x ht) (by positivity))
        (hM _ x hx') (norm_nonneg _) (by positivity)
    · rw [((hoff x ht).iteratedFDeriv ℝ n).eq_of_nhds]
      exact le_max_of_le_left (by simp)
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [g, hy]

end ChamberExtension

namespace Walls
open ChamberExtension
attribute [local instance] finite
variable (W : Walls V)

def oriented (c : Set W.I) (i : W.I) : V →L[ℝ] ℝ :=
  open Classical in if i ∈ c then W.form i else -W.form i

theorem sector_iff (c : Set W.I) (x : V) :
    x ∈ W.sector c ↔ ∀ i, 0 < W.oriented c i x := by
  classical
  constructor
  · rintro ⟨hx, rfl⟩ i
    have hn := hx i
    simp only [oriented, sign, mem_ofPred_eq]
    by_cases hi : 0 < W.form i x <;> simp [hi]
    grind
  · intro h
    have he : ∀ i, W.form i x ≠ 0 ∧ (0 < W.form i x ↔ i ∈ c) := by
      intro i
      specialize h i
      by_cases hi : i ∈ c <;> simp [oriented, hi] at h ⊢ <;> grind
    exact ⟨fun i => (he i).1, Set.ext fun i => (he i).2⟩

theorem sector_open (c : Set W.I) : IsOpen (W.sector c) := by
  rw [show W.sector c = {x | ∀ i, 0 < W.oriented c i x} from Set.ext (W.sector_iff c)]
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (W.oriented c i).continuous

variable [FiniteDimensional ℝ V] [CompleteSpace F]

/-- Local smooth extensions from a sector only need bounds inside the open sector. -/
theorem extend_sector (c : Set W.I) {U : Set V} (hu : IsOpen U) (h0 : (0 : V) ∈ U)
    (h : BoundedSmooth (W.sector c ∩ U) f) :
    ∃ g : V → F, BoundedSmooth univ g ∧ g =ᶠ[𝓝[W.sector c] (0 : V)] f := by
  classical
  by_cases hc : (W.sector c).Nonempty
  · obtain ⟨k, hk, hkf⟩ := cutoff (W.sector_open c) hu h0 h
    let := Fintype.ofFinite W.I
    have he : W.sector c = cone (W.oriented c) Finset.univ := by
      ext x
      simp [W.sector_iff, cone]
    rw [he] at hc hk ⊢
    obtain ⟨g, hg, hgk⟩ := extend_cone _ _ hc hk
    exact ⟨g, hg, (hgk.eventuallyEq_of_mem self_mem_nhdsWithin).trans
      (hkf.filter_mono nhdsWithin_le_nhds)⟩
  · rw [not_nonempty_iff_eq_empty.mp hc]
    exact ⟨0, ⟨contDiffOn_const, fun n => ⟨0, by simp⟩⟩, by simp [Filter.EventuallyEq]⟩

end Walls
end Langlands.Endoscopy.GeometricTransfer
