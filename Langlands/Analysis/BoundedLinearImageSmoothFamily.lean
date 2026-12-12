import Langlands.Analysis.BoundedLinearImageSmoothFamilyStatement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Joint smoothness of bounded linear images

The evaluation maps are continuous linear in the input vector. Uniform bounds on
the derivatives of the images control their variation in the operator norm.
-/

set_option autoImplicit false

namespace Langlands.Analysis

open Filter Set
open scoped ContDiff _root_.Topology

universe u v w z

section Estimates

variable {M F W : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def HasLocalDerivativeBounds (T : W →ₗ[ℝ] M → F) (U : Set M) (n : ℕ) : Prop :=
  ∀ x₀ ∈ U, ∀ j ≤ n, ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ f : W,
    ‖iteratedFDeriv ℝ j (T f) x‖ ≤ C * ‖f‖

private noncomputable def evaluation (T : W →ₗ[ℝ] M → F) (x : M) : W →L[ℝ] F :=
  by
    classical
    exact if h : ∃ C : ℝ, ∀ f : W, ‖T f x‖ ≤ C * ‖f‖ then
      ((LinearMap.proj x).comp T).mkContinuousOfExistsBound h
    else 0

omit [NormedAddCommGroup M] [NormedSpace ℝ M] in
private theorem evaluation_apply (T : W →ₗ[ℝ] M → F) {x : M}
    (h : ∃ C : ℝ, ∀ f : W, ‖T f x‖ ≤ C * ‖f‖) (f : W) :
    evaluation T x f = T f x := by
  rw [evaluation, dite_eq_left h]
  rfl

private theorem zero_order_bound {T : W →ₗ[ℝ] M → F} {U : Set M} {n : ℕ} {x : M}
    (h : HasLocalDerivativeBounds T U n) (hx : x ∈ U) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ f : W, ‖T f y‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := h x hx 0 (Nat.zero_le n)
  exact ⟨C, by simpa only [norm_iteratedFDeriv_zero] using hC⟩

private theorem continuousOn_joint_evaluation {T : W →ₗ[ℝ] M → F} {U : Set M}
    (hcont : ∀ f : W, ContinuousOn (T f) U) (hbound : HasLocalDerivativeBounds T U 0)
    (hU : IsOpen U) : ContinuousOn (fun p : M × W => T p.2 p.1) (U ×ˢ univ) := by
  intro p hp
  have hx : p.1 ∈ U := hp.1
  obtain ⟨C, hC⟩ := zero_order_bound hbound hx
  apply ContinuousAt.continuousWithinAt
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have hfst : Tendsto (Prod.fst : M × W → M) (𝓝 p) (𝓝 p.1) := continuous_fst.tendsto p
  have hsnd : ContinuousAt (fun q : M × W => (max C 0) * ‖q.2 - p.2‖) p :=
    continuousAt_const.mul (continuous_snd.continuousAt.sub continuousAt_const).norm
  have hsmall : ∀ᶠ q : M × W in 𝓝 p, max C 0 * ‖q.2 - p.2‖ < ε / 2 := by
    have h := Metric.continuousAt_iff'.1 hsnd (ε / 2) (by positivity)
    simpa only [sub_self, norm_zero, mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (le_max_right C 0) (norm_nonneg _))] using h
  have hspace := (Metric.continuousAt_iff'.1 ((hcont p.2).continuousAt (hU.mem_nhds hx)))
    (ε / 2) (by positivity)
  filter_upwards [hfst.eventually hC, hfst.eventually hspace, hsmall] with q hq hqspace hqsmall
  calc
    dist (T q.2 q.1) (T p.2 p.1) ≤
        dist (T q.2 q.1) (T p.2 q.1) + dist (T p.2 q.1) (T p.2 p.1) := dist_triangle _ _ _
    _ = ‖T (q.2 - p.2) q.1‖ + dist (T p.2 q.1) (T p.2 p.1) := by
      rw [dist_eq_norm, map_sub, Pi.sub_apply]
    _ ≤ max C 0 * ‖q.2 - p.2‖ + dist (T p.2 q.1) (T p.2 p.1) :=
      add_le_add ((hq (q.2 - p.2)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) le_rfl
    _ < ε := by linarith

private theorem eventually_operator_remainder
    {A : M → W →L[ℝ] F} {D : M → W →L[ℝ] M →L[ℝ] F}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hD : ∀ y ∈ U, ∀ f : W, HasFDerivAt (fun t => A t f) (D y f) y)
    (L : W →L[ℝ] M →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ y in 𝓝 x, ‖D y - L‖ ≤ C) :
    ∀ᶠ y in 𝓝 x, ‖A y - A x - L.flip (y - x)‖ ≤ C * ‖y - x‖ := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hmem.and hbound)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun f => ?_
  have hderiv : ∀ t ∈ Metric.ball x r, HasFDerivWithinAt
      (fun t => A t f - L f t) (D t f - L f) (Metric.ball x r) t :=
    fun t ht => ((hD t (hball t ht).1 f).sub (L f).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ t ∈ Metric.ball x r, ‖D t f - L f‖ ≤ C * ‖f‖ := by
    intro t ht
    calc
      ‖D t f - L f‖ = ‖(D t - L) f‖ := rfl
      _ ≤ ‖D t - L‖ * ‖f‖ := (D t - L).le_opNorm f
      _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (hball t ht).2 (norm_nonneg _)
  have h := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hb
    (Metric.mem_ball_self hr) hy
  calc
    ‖(A y - A x - L.flip (y - x)) f‖ = ‖(A y f - L f y) - (A x f - L f x)‖ := by
      simp only [sub_apply, ContinuousLinearMap.flip_apply, map_sub]
      abel_nf
    _ ≤ C * ‖f‖ * ‖y - x‖ := h
    _ = C * ‖y - x‖ * ‖f‖ := mul_right_comm _ _ _

omit [NormedSpace ℝ M] in
private theorem continuousAt_of_eventually_norm_sub_le
    {A : M → W →L[ℝ] F} {x : M} {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ ≤ C * ‖y - x‖) : ContinuousAt A x := by
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have hc : ContinuousAt (fun y : M => C * ‖y - x‖) x :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
  have hsmall : ∀ᶠ y in 𝓝 x, C * ‖y - x‖ < ε := by
    have hc' := Metric.continuousAt_iff'.1 hc ε hε
    filter_upwards [hc'] with y hy
    simp only [sub_self, norm_zero, mul_zero, Real.dist_eq, sub_zero] at hy
    exact (le_abs_self _).trans_lt hy
  filter_upwards [h, hsmall] with y hy hεy
  rw [dist_eq_norm]
  exact hy.trans_lt hεy

private theorem hasFDerivAt_joint_evaluation
    {A : M → W →L[ℝ] F} {p : M × W} {L : M →L[ℝ] F}
    (hA : ContinuousAt A p.1) (hL : HasFDerivAt (fun x => A x p.2) L p.1) :
    HasFDerivAt (fun q : M × W => A q.1 q.2)
      (L.comp (ContinuousLinearMap.fst ℝ M W) +
        (A p.1).comp (ContinuousLinearMap.snd ℝ M W)) p := by
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have hfst : Tendsto (Prod.fst : M × W → M) (𝓝 p) (𝓝 p.1) := continuous_fst.tendsto p
  have hεhalf : 0 < ε / 2 := by positivity
  have hspace := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hL) hεhalf
  have hcross := Metric.continuousAt_iff'.1 hA (ε / 2) hεhalf
  filter_upwards [hfst.eventually hspace, hfst.eventually hcross] with q hq hqcross
  change ‖A q.1 p.2 - A p.1 p.2 - L (q.1 - p.1)‖ ≤ ε / 2 * ‖q.1 - p.1‖ at hq
  change dist (A q.1) (A p.1) < ε / 2 at hqcross
  rw [dist_eq_norm] at hqcross
  change ‖A q.1 q.2 - A p.1 p.2 - (L (q.1 - p.1) + A p.1 (q.2 - p.2))‖ ≤
    ε * ‖q - p‖
  calc
    _ = ‖(A q.1 p.2 - A p.1 p.2 - L (q.1 - p.1)) + (A q.1 - A p.1) (q.2 - p.2)‖ := by
      simp only [sub_apply, map_sub]
      abel_nf
    _ ≤ ‖A q.1 p.2 - A p.1 p.2 - L (q.1 - p.1)‖ +
        ‖(A q.1 - A p.1) (q.2 - p.2)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖q.1 - p.1‖ + ε / 2 * ‖q.2 - p.2‖ :=
      add_le_add hq (((A q.1 - A p.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hqcross.le (norm_nonneg _)))
    _ ≤ ε / 2 * ‖q - p‖ + ε / 2 * ‖q - p‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (q - p)) hεhalf.le)
        (mul_le_mul_of_nonneg_left (norm_snd_le (q - p)) hεhalf.le)
    _ = ε * ‖q - p‖ := by ring

private noncomputable def derivativeMap (T : W →ₗ[ℝ] M → F) (U : Set M)
    (h : ∀ f : W, ∀ x ∈ U, DifferentiableAt ℝ (T f) x) :
    W →ₗ[ℝ] M → M →L[ℝ] F := by
  classical
  refine
    { toFun := fun f x => if x ∈ U then fderiv ℝ (T f) x else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext x
    by_cases hx : x ∈ U
    · simpa only [hx, ite_true, map_add, Pi.add_apply] using fderiv_add (h f x hx) (h g x hx)
    · simp [hx]
  · intro c f
    funext x
    by_cases hx : x ∈ U
    · simpa only [hx, ite_true, map_smul, Pi.smul_apply, RingHom.id_apply] using
        fderiv_const_smul (h f x hx) c
    · simp [hx]

private theorem derivativeMap_apply {T : W →ₗ[ℝ] M → F} {U : Set M}
    {h : ∀ f : W, ∀ x ∈ U, DifferentiableAt ℝ (T f) x} {x : M}
    (hx : x ∈ U) (f : W) : derivativeMap T U h f x = fderiv ℝ (T f) x := by
  simp [derivativeMap, hx]

private theorem derivativeMap_localBounds {T : W →ₗ[ℝ] M → F} {U : Set M} {n : ℕ}
    {h : ∀ f : W, ∀ x ∈ U, DifferentiableAt ℝ (T f) x} (hU : IsOpen U)
    (hbound : HasLocalDerivativeBounds T U (n + 1)) :
    HasLocalDerivativeBounds (derivativeMap T U h) U n := by
  intro x hx j hj
  obtain ⟨C, hC⟩ := hbound x hx (j + 1) (Nat.succ_le_succ hj)
  refine ⟨C, ?_⟩
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  filter_upwards [hC, hmem] with y hy hyU
  intro f
  have heq : derivativeMap T U h f =ᶠ[𝓝 y] fderiv ℝ (T f) :=
    (show ∀ᶠ t in 𝓝 y, t ∈ U from hU.mem_nhds hyU).mono fun _ ht => derivativeMap_apply ht f
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, norm_iteratedFDeriv_fderiv]
  exact hy f

end Estimates

private theorem smooth_joint_evaluation {M : Type u} {W : Type w}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set M} (hU : IsOpen U) (n : ℕ) :
    ∀ (F : Type (max u z)) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : W →ₗ[ℝ] M → F),
      (∀ f : W, ContDiffOn ℝ n (T f) U) → HasLocalDerivativeBounds T U n →
      ContDiffOn ℝ n (fun p : M × W => T p.2 p.1) (U ×ˢ univ) ∧
        ∀ m : ℕ, m < n → ContDiffOn ℝ m (evaluation T) U := by
  induction n with
  | zero =>
    intro F _ _ T hreg hbound
    exact ⟨contDiffOn_zero.2 (continuousOn_joint_evaluation
      (fun f => (hreg f).continuousOn) hbound hU), fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | succ n ih =>
    intro F _ _ T hreg hbound
    have hdiff : ∀ f : W, ∀ x ∈ U, DifferentiableAt ℝ (T f) x := by
      intro f x hx
      exact ((hreg f).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    let T' := derivativeMap T U hdiff
    let D := evaluation T'
    have hreg' (f : W) : ContDiffOn ℝ n (T' f) U :=
      ((hreg f).fderiv_of_isOpen hU (by simp [Nat.cast_succ])).congr
        (fun _ hx => derivativeMap_apply hx f)
    have hbound' : HasLocalDerivativeBounds T' U n := derivativeMap_localBounds hU hbound
    have hres := ih (M →L[ℝ] F) T' hreg' hbound'
    have happly (x : M) (hx : x ∈ U) (f : W) : evaluation T x f = T f x := by
      obtain ⟨C, hC⟩ := zero_order_bound hbound hx
      exact evaluation_apply T ⟨C, hC.self_of_nhds⟩ f
    have hDapply (x : M) (hx : x ∈ U) (f : W) : D x f = T' f x := by
      obtain ⟨C, hC⟩ := zero_order_bound hbound' hx
      exact evaluation_apply T' ⟨C, hC.self_of_nhds⟩ f
    have hslice : ∀ x ∈ U, ∀ f : W,
        HasFDerivAt (fun y => evaluation T y f) (D x f) x := by
      intro x hx f
      rw [hDapply x hx f, derivativeMap_apply hx f]
      exact (hdiff f x hx).hasFDerivAt.congr_of_eventuallyEq
        ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun y hy => happly y hy f)
    have hAcont (x : M) (hx : x ∈ U) : ContinuousAt (evaluation T) x := by
      obtain ⟨C, hC⟩ := zero_order_bound hbound' hx
      have hDbound : ∀ᶠ y in 𝓝 x, ‖D y - 0‖ ≤ max C 0 := by
        filter_upwards [hC] with y hy
        rw [sub_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun f => ?_
        change ‖evaluation T' y f‖ ≤ _
        rw [evaluation_apply T' ⟨C, hy⟩ f]
        exact (hy f).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
      apply continuousAt_of_eventually_norm_sub_le
      simpa using eventually_operator_remainder hU hx hslice 0 (le_max_right C 0) hDbound
    have hAsmooth : ContDiffOn ℝ n (evaluation T) U := by
      cases n with
      | zero => exact contDiffOn_zero.2 fun x hx => (hAcont x hx).continuousWithinAt
      | succ k =>
        have hDreg : ContDiffOn ℝ k D U := hres.2 k (Nat.lt_succ_self k)
        have hAderiv (x : M) (hx : x ∈ U) :
            HasFDerivAt (evaluation T) (D x).flip x := by
          refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
          have hDcont := hDreg.continuousOn.continuousAt (hU.mem_nhds hx)
          have hDbound : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ ≤ ε := by
            filter_upwards [Metric.continuousAt_iff'.1 hDcont ε hε] with y hy
            exact (by simpa only [dist_eq_norm] using hy.le)
          exact eventually_operator_remainder hU hx hslice (D x) hε.le hDbound
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
        refine ⟨fun x hx => (hAderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        have hflip : ContDiff ℝ k
            (ContinuousLinearMap.flip : (W →L[ℝ] M →L[ℝ] F) → (M →L[ℝ] W →L[ℝ] F)) := by
          apply IsBoundedLinearMap.contDiff
          exact ⟨⟨ContinuousLinearMap.flip_add, ContinuousLinearMap.flip_smul⟩,
            ⟨1, zero_lt_one, fun L => by simp⟩⟩
        exact (hflip.comp_contDiffOn hDreg).congr fun x hx => (hAderiv x hx).fderiv
    refine ⟨?_, fun m hm => hAsmooth.of_le (by exact_mod_cast Nat.lt_succ_iff.mp hm)⟩
    let S : Set (M × W) := U ×ˢ univ
    let leftComp := (ContinuousLinearMap.compL ℝ (M × W) M F).flip
      (ContinuousLinearMap.fst ℝ M W)
    let rightComp := (ContinuousLinearMap.compL ℝ (M × W) W F).flip
      (ContinuousLinearMap.snd ℝ M W)
    have hS : IsOpen S := hU.prod isOpen_univ
    have hjoint (p : M × W) (hp : p ∈ S) :
        HasFDerivAt (fun q : M × W => T q.2 q.1)
          (leftComp (T' p.2 p.1) + rightComp (evaluation T p.1)) p := by
      have hx : p.1 ∈ U := hp.1
      have hj := hasFDerivAt_joint_evaluation (hAcont p.1 hx) (hslice p.1 hx p.2)
      rw [hDapply p.1 hx p.2] at hj
      exact hj.congr_of_eventuallyEq
        ((show ∀ᶠ q in 𝓝 p, q ∈ S from hS.mem_nhds hp).mono
          fun q hq => (happly q.1 hq.1 q.2).symm)
    change ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) _ S
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun p hp => (hjoint p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hAcomp := hAsmooth.comp (contDiffOn_fst (s := S)) (fun _ hp => hp.1)
    exact ((leftComp.contDiff.comp_contDiffOn hres.1).add
      (rightComp.contDiff.comp_contDiffOn hAcomp)).congr fun p hp => (hjoint p hp).fderiv

/-- Local derivative bounds for the images of a linear map give joint smoothness
and allow each parameter derivative to pass through pointwise evaluation. -/
theorem boundedLinearImageSmoothFamily : BoundedLinearImageSmoothFamilyStatement.{u, v, w, z} := by
  intro M _ _ V _ _ W _ _ F _ _ n U hU T hreg hbound family hfamily
  let e : F ≃ₗᵢ[ℝ] ULift.{u} F := (LinearIsometryEquiv.ulift ℝ F).symm
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Tlift := (L.toLinearMap.compLeft M).comp T
  have hlift_apply (f : W) : Tlift f = e ∘ T f := rfl
  have hlift_reg (f : W) : ContDiffOn ℝ n (Tlift f) U :=
    L.contDiff.comp_contDiffOn (hreg f)
  have hlift_bound : HasLocalDerivativeBounds Tlift U n := by
    intro x hx j hj
    obtain ⟨C, hC⟩ := hbound x hx j hj
    refine ⟨C, hC.mono fun y hy f => ?_⟩
    rw [hlift_apply, e.norm_iteratedFDeriv_comp_left]
    exact hy f
  have hjointLift := (smooth_joint_evaluation hU n _ Tlift hlift_reg hlift_bound).1
  have hjoint : ContDiffOn ℝ n (fun p : M × W => T p.2 p.1) (U ×ˢ univ) :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      hjointLift).congr fun p _ => (e.symm_apply_apply (T p.2 p.1)).symm
  refine ⟨hjoint.comp (contDiff_fst.prodMk (hfamily.comp contDiff_snd)).contDiffOn
    (fun p hp => ⟨hp.1, mem_univ (family p.2)⟩), ?_⟩
  intro x hx k hk a w
  obtain ⟨C, hC⟩ := zero_order_bound hbound hx
  have happly := evaluation_apply T (x := x) ⟨C, hC.self_of_nhds⟩
  have heq : (fun a' => T (family a') x) = evaluation T x ∘ family :=
    funext fun a' => (happly (family a')).symm
  rw [heq, (evaluation T x).iteratedFDeriv_comp_left hfamily.contDiffAt (by exact_mod_cast hk)]
  exact happly _

end Langlands.Analysis
