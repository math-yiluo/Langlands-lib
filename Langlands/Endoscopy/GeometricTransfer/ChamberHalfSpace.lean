import Langlands.Endoscopy.GeometricTransfer.ChamberReflection
import Langlands.Analysis.GenericSegmentSmoothExtension
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Reflected extension across one open half-space -/

noncomputable section
open Filter Set Topology Langlands.Analysis
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ChamberExtension

universe u w
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness on an open set with bounds uniform up to its boundary. -/
structure BoundedSmooth (s : Set V) (f : V → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f s
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C

namespace BoundedSmooth
variable {s : Set V} {f : V → F} (h : BoundedSmooth s f)
include h

theorem derivative (ho : IsOpen s) : BoundedSmooth s (fderiv ℝ f) where
  smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp h.smooth).2
  bound n := by
    obtain ⟨C, hc⟩ := h.bound (n + 1)
    exact ⟨C, fun x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hc x hx⟩

theorem differentiable (ho : IsOpen s) (x : V) (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp h.smooth).1 x hx).differentiableAt
    (ho.mem_nhds hx)

theorem bounded : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C := by
  obtain ⟨C, hc⟩ := h.bound 0
  exact ⟨C, fun x hx => by simpa only [norm_iteratedFDeriv_zero] using hc x hx⟩

variable [CompleteSpace F]

theorem limit (ho : IsOpen s) (hc : Convex ℝ s) (x : V) (hx : x ∈ closure s) :
    ∃ y, Tendsto f (𝓝[s] x) (𝓝 y) := by
  obtain ⟨C, hC⟩ := (h.derivative ho).bounded
  exact exists_tendsto_of_norm_sub_le hx (r := 1) zero_lt_one (C := C) fun _ hy _ hz =>
    hc.norm_image_sub_le_of_norm_fderiv_le (h.differentiable ho) hC hy.1 hz.1

theorem continuous_closure (ho : IsOpen s) (hc : Convex ℝ s) :
    ContinuousOn (extendFrom s f) (closure s) :=
  continuousOn_extendFrom (Subset.refl _) (h.limit ho hc)

theorem bounded_closure (ho : IsOpen s) (hc : Convex ℝ s) :
    ∃ C : ℝ, ∀ x ∈ closure s, ‖extendFrom s f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨C, fun x hx => ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto (tendsto_extendFrom (h.limit ho hc x hx)).norm
    (eventually_mem_nhdsWithin.mono hC)

end BoundedSmooth

/-- The inward direction may be tangent to some of the other half-spaces.
The domain is preserved by all its nonnegative translations. -/
structure Slice (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  U : Set V
  op : IsOpen U
  convex : Convex ℝ U
  ℓ : V →L[ℝ] ℝ
  v : V
  unit : ℓ v = 1
  stable : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ U

namespace Slice
variable (S : Slice V) {W : Extrapolation} (D : Operators W F)

def pos := S.U ∩ {x | 0 < S.ℓ x}
def neg := S.U ∩ {x | S.ℓ x < 0}

theorem pos_open : IsOpen S.pos := S.op.inter (isOpen_lt continuous_const S.ℓ.continuous)
theorem neg_open : IsOpen S.neg := S.op.inter (isOpen_lt S.ℓ.continuous continuous_const)

theorem pos_convex : Convex ℝ S.pos :=
  S.convex.inter (convex_halfSpace_gt S.ℓ.toLinearMap.isLinear 0)

theorem neg_convex : Convex ℝ S.neg :=
  S.convex.inter (convex_halfSpace_lt S.ℓ.toLinearMap.isLinear 0)

def projection : V →L[ℝ] V := S.ℓ.smulRight S.v

theorem reflect_mem {x : V} (hx : x ∈ S.neg) (i : W.I) :
    W.reflect S.projection i x ∈ S.pos := by
  have hn : S.ℓ x < 0 := hx.2
  have hb := W.large i
  have he : W.reflect S.projection i x = x + (W.b i * -S.ℓ x) • S.v := by
    simp [Extrapolation.reflect, projection, mul_smul, sub_eq_add_neg]
  rw [he]
  refine ⟨S.stable x hx.1 _ (mul_nonneg (zero_lt_one.trans hb).le (neg_nonneg.mpr hn.le)), ?_⟩
  change 0 < S.ℓ _
  rw [map_add, map_smul, S.unit, smul_eq_mul, mul_one]
  nlinarith [mul_pos (sub_pos.mpr hb) (neg_pos.mpr hn)]

/-- Continue each linear reflection by the identity on the positive side. -/
def fold (b : ℝ) (x : V) := x + (b * max 0 (-S.ℓ x)) • S.v

theorem fold_continuous (b : ℝ) : Continuous (S.fold b) :=
  continuous_id.add ((continuous_const.mul (continuous_const.max S.ℓ.continuous.neg)).smul
    continuous_const)

theorem fold_eq {x : V} (hx : 0 ≤ S.ℓ x) (b : ℝ) : S.fold b x = x := by
  simp [fold, max_eq_left (neg_nonpos.mpr hx)]

theorem fold_reflect {x : V} (hx : x ∈ S.neg) (i : W.I) :
    S.fold (W.b i) x = W.reflect S.projection i x := by
  have hn : S.ℓ x < 0 := hx.2
  simp [fold, max_eq_right (neg_nonneg.mpr hn.le), Extrapolation.reflect, projection,
    mul_smul, sub_eq_add_neg]

theorem fold_mem (i : W.I) : MapsTo (S.fold (W.b i)) S.U (closure S.pos) := by
  intro x hx
  rcases lt_or_ge (S.ℓ x) 0 with h | h
  · rw [S.fold_reflect ⟨hx, h⟩ i]
    exact subset_closure (S.reflect_mem ⟨hx, h⟩ i)
  rw [S.fold_eq h]
  have ht : Tendsto (fun t : ℝ => x + t • S.v) (𝓝[>] 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • S.v)).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h' : 0 < t := ht
  refine ⟨S.stable x hx _ h'.le, ?_⟩
  change 0 < S.ℓ _
  simpa [S.unit] using add_pos_of_nonneg_of_pos h h'

def extend (f : V → F) (x : V) :=
  ∑' i, D.A i (extendFrom S.pos f (S.fold (W.b i) x))

variable {f : V → F}

theorem agrees (h : BoundedSmooth S.pos f) : EqOn (S.extend D f) f S.pos := by
  intro x hx
  have hp : 0 < S.ℓ x := hx.2
  simp only [extend, S.fold_eq hp.le, extendFrom_extends h.smooth.continuousOn x hx]
  exact (D.sum_apply _).tsum_eq

theorem reflected (h : BoundedSmooth S.pos f) : EqOn (S.extend D f)
    (fun x => ∑' i, D.A i (f (W.reflect S.projection i x))) S.neg := by
  intro x hx
  unfold extend
  exact tsum_congr fun i => by rw [S.fold_reflect hx i,
    extendFrom_extends h.smooth.continuousOn _ (S.reflect_mem hx i)]

variable [CompleteSpace F]

theorem continuous (h : BoundedSmooth S.pos f) : ContinuousOn (S.extend D f) S.U := by
  obtain ⟨C, hC⟩ := h.bounded_closure S.pos_open S.pos_convex
  refine continuousOn_tsum (fun i => (D.A i).continuous.comp_continuousOn
    ((h.continuous_closure S.pos_open S.pos_convex).comp (S.fold_continuous _).continuousOn
      (S.fold_mem i))) (D.summable.mul_right C) (fun i x hx => ?_)
  exact ((D.A i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _ (S.fold_mem i hx))
    (norm_nonneg _))

theorem bounded (h : BoundedSmooth S.pos f) : ∃ M : ℝ, ∀ x ∈ S.U, ‖S.extend D f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.bounded_closure S.pos_open S.pos_convex
  refine ⟨_, fun x hx => tsum_of_norm_bounded (D.summable.mul_right C).hasSum (fun i => ?_)⟩
  exact ((D.A i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _ (S.fold_mem i hx))
    (norm_nonneg _))

theorem negative_derivative (h : BoundedSmooth S.pos f) {x : V} (hx : x ∈ S.neg) :
    HasFDerivAt (S.extend D f) (S.extend (D.derivative S.projection) (fderiv ℝ f) x) x := by
  let E := D.derivative S.projection
  obtain ⟨C, hc⟩ := h.bounded
  obtain ⟨M, hm⟩ := (h.derivative S.pos_open).bounded
  rw [S.reflected E (h.derivative S.pos_open) hx]
  refine HasFDerivAt.congr_of_eventuallyEq ?_
    ((S.reflected D h).eventuallyEq_of_mem (S.neg_open.mem_nhds hx))
  refine hasFDerivAt_tsum_of_isPreconnected
    (f := fun i y => D.A i (f (W.reflect S.projection i y)))
    (f' := fun i y => E.A i (fderiv ℝ f (W.reflect S.projection i y)))
    (E.summable.mul_right M) S.neg_open
    S.neg_convex.isPreconnected (fun i y hy => ?_) (fun i y hy => ?_) hx ?_ hx
  · exact (D.A i).hasFDerivAt.comp y ((h.differentiable S.pos_open _ (S.reflect_mem hy i)).hasFDerivAt.comp y
      (W.reflect S.projection i).hasFDerivAt)
  · exact ((E.A i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm _ (S.reflect_mem hy i))
      (norm_nonneg _))
  · exact Summable.of_norm_bounded (D.summable.mul_right C) fun i =>
      ((D.A i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc _ (S.reflect_mem hx i))
        (norm_nonneg _))

variable [FiniteDimensional ℝ V]

omit [CompleteSpace F] in
private theorem across {g : V → F} {g' : V → V →L[ℝ] F}
    (hg : ContinuousOn g S.U) (hg' : ContinuousOn g' S.U)
    (hd : ∀ x ∈ S.U, S.ℓ x ≠ 0 → HasFDerivAt g (g' x) x) {x : V} (hx : x ∈ S.U) :
    HasFDerivAt g (g' x) x := by
  let A := S.U ∩ {z | S.ℓ z ≠ 0}
  have ha : IsOpen A := S.op.inter (isOpen_ne_fun S.ℓ.continuous continuous_const)
  have hn : S.ℓ ≠ 0 := by
    intro e
    have he := S.unit
    rw [e] at he
    exact zero_ne_one he
  have hcl : S.U ⊆ closure A := by
    simpa only [A, inter_def, mem_ofPred_eq, forall_const] using
      subset_closure_forall_ne_zero S.op (fun _ : Unit => S.ℓ) (fun _ => hn)
  have hgen : S.U ×ˢ S.U ⊆ closure {p : V × V | IsGenericSegment A S.U p.1 p.2} := by
    refine subset_closure_genericSegments_of_hyperplanes S.op S.convex (fun _ : Unit => S.ℓ)
      (fun _ => hn) (fun _ : Empty => S.ℓ) (fun _ => S.ℓ) (fun j => nomatch j)
      (fun z hz he => ⟨hz, he ()⟩) (fun z hz he => ⟨(), ?_⟩) (fun _ hz _ _ => hz)
    exact by_contra fun h => he ⟨hz, h⟩
  have h₁ : ∀ z ∈ S.U, ∃ L, Tendsto g (𝓝[A] z) (𝓝 L) :=
    fun z hz => ⟨_, (hg z hz).mono inter_subset_left⟩
  have h₂ : ∀ z ∈ S.U, ∃ L, Tendsto g' (𝓝[A] z) (𝓝 L) :=
    fun z hz => ⟨_, (hg' z hz).mono inter_subset_left⟩
  have h := hasFDerivAt_extendFrom_of_genericSegments S.op ha hcl hgen
    (fun z hz => hd z hz.1 hz.2) (hg'.mono inter_subset_left) h₁ h₁ h₂ h₂ hx
  rw [extendFrom_eq (hcl hx) ((hg' x hx).mono inter_subset_left)] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [S.op.mem_nhds hx] with z hz
  exact (extendFrom_eq (hcl hz) ((hg z hz).mono inter_subset_left)).symm

theorem hasFDerivAt (h : BoundedSmooth S.pos f) {x : V} (hx : x ∈ S.U) :
    HasFDerivAt (S.extend D f) (S.extend (D.derivative S.projection) (fderiv ℝ f) x) x := by
  have h' := h.derivative S.pos_open
  refine S.across (S.continuous D h) (S.continuous _ h') ?_ hx
  intro y hy hn
  rcases lt_or_gt_of_ne hn with hy' | hy'
  · exact S.negative_derivative D h ⟨hy, hy'⟩
  · have hp : y ∈ S.pos := ⟨hy, hy'⟩
    rw [S.agrees _ h' hp]
    exact (h.differentiable S.pos_open y hp).hasFDerivAt.congr_of_eventuallyEq
      ((S.agrees D h).eventuallyEq_of_mem (S.pos_open.mem_nhds hp))

private def Order (s : Set V) (g : V → F) (n : ℕ) : Prop :=
  ContDiffOn ℝ n g s ∧ ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n g x‖ ≤ C

omit [FiniteDimensional ℝ V] in
private theorem order_zero (h : BoundedSmooth S.pos f) : Order S.U (S.extend D f) 0 := by
  simpa only [Order, Nat.cast_zero, contDiffOn_zero, norm_iteratedFDeriv_zero] using
    And.intro (S.continuous D h) (S.bounded D h)

private theorem order_succ (h : BoundedSmooth S.pos f) (n : ℕ)
    (ih : Order S.U (S.extend (D.derivative S.projection) (fderiv ℝ f)) n) :
    Order S.U (S.extend D f) (n + 1) := by
  have he : EqOn (fderiv ℝ (S.extend D f)) (S.extend (D.derivative S.projection)
      (fderiv ℝ f)) S.U := fun _ hx => (S.hasFDerivAt D h hx).fderiv
  constructor
  · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen S.op]
    exact ⟨fun _ hx => (S.hasFDerivAt D h hx).differentiableAt.differentiableWithinAt,
      by simp, ih.1.congr he⟩
  · obtain ⟨C, hc⟩ := ih.2
    refine ⟨C, fun x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,
      ((he.eventuallyEq_of_mem (S.op.mem_nhds hx)).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    exact hc x hx

private theorem order_all (n : ℕ) {Y : Type (max u w)} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (B : Operators W Y) {g : V → Y} (h : BoundedSmooth S.pos g) :
    Order S.U (S.extend B g) n := by
  induction n generalizing Y with
  | zero => exact S.order_zero B h
  | succ n ih =>
    exact S.order_succ B h n (ih _ (h.derivative S.pos_open))

/-- Extension over the wall preserves all derivative bounds, allowing
further extensions past other faces. -/
theorem boundedSmooth (h : BoundedSmooth S.pos f) : BoundedSmooth S.U (S.extend D f) := by
  have ho : ∀ n, Order S.U (S.extend D f) n := by
    intro n
    cases n with
    | zero => exact S.order_zero D h
    | succ n => exact S.order_succ D h n (S.order_all n _ (h.derivative S.pos_open))
  exact ⟨contDiffOn_infty.mpr fun n => (ho n).1, fun n => (ho n).2⟩

end Slice
end Langlands.Endoscopy.GeometricTransfer.ChamberExtension
