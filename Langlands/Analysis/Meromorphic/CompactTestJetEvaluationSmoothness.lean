import Langlands.Analysis.Meromorphic.CompactTestJetSlice
import Mathlib.Analysis.Calculus.MeanValue

/-! # Operator-valued evaluation of finite compact test jets -/

noncomputable section

open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Analysis

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

private abbrev JetOperator (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] :=
  X →L[ℂ] Y

private abbrev RealOperator (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  X →L[ℝ] Y

/-- Complex-linear operators on finite compact test jets, with the finite jet
norm on the source. -/
abbrev CompactTestJetOperator (K : Compacts W) (q : ℕ) (Y : Type*)
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] :=
  JetOperator (compactTestJetSpace (F := F) K q) Y

/-- Evaluate one derivative coordinate of a finite jet at a given point. -/
def compactTestJetCoordEval (K : Compacts W) (q : ℕ) (i : Fin (q + 1)) (x : W) :
    CompactTestJetOperator (F := F) K q (W [×i.val]→L[ℝ] F) :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (compactTestJetSpace (F := F) K q).subtypeL)

@[simp]
theorem compactTestJetCoordEval_apply (K : Compacts W) (q : ℕ) (i : Fin (q + 1)) (x : W)
    (j : compactTestJetSpace (F := F) K q) :
    compactTestJetCoordEval K q i x j = j.val i x := rfl

theorem norm_compactTestJetCoordEval_apply_le (K : Compacts W) (q : ℕ) (i : Fin (q + 1))
    (x : W) (j : compactTestJetSpace (F := F) K q) :
    ‖compactTestJetCoordEval K q i x j‖ ≤ ‖j‖ :=
  ((j.val i).norm_coe_le_norm x).trans (norm_le_pi_norm j.val i)

theorem norm_compactTestJetCoordEval_le (K : Compacts W) (q : ℕ) (i : Fin (q + 1)) (x : W) :
    ‖compactTestJetCoordEval (F := F) K q i x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun j => by
    rw [one_mul]
    exact norm_compactTestJetCoordEval_apply_le K q i x j

/-- A derivative coordinate varies Lipschitz-continuously in operator norm
as soon as the jet also controls the next derivative. -/
theorem norm_compactTestJetCoordEval_sub_le (K : Compacts W) (q : ℕ) (i : Fin (q + 1))
    (hi : i.val < q) (x y : W) :
    ‖compactTestJetCoordEval (F := F) K q i y - compactTestJetCoordEval K q i x‖ ≤ ‖y - x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro j
  obtain ⟨f, hf⟩ := j.property
  have he (k : Fin (q + 1)) (z : W) :
      iteratedFDeriv ℝ k.val f z = compactTestJetCoordEval K q k z j := by
    change (compactTestJetCoordinates K q f) = j.val at hf
    exact (congrFun (compactTestJetCoordinates_apply K q k f) z).symm.trans
      (congrArg (fun v : CompactTestJetCoordinates W F q => v k z) hf)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ i.val f) :=
    f.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast hi)
  have hb (z : W) : ‖fderiv ℝ (iteratedFDeriv ℝ i.val f) z‖ ≤ ‖j‖ := by
    let i' : Fin (q + 1) := ⟨i.val + 1, by omega⟩
    rw [norm_fderiv_iteratedFDeriv]
    change ‖iteratedFDeriv ℝ i'.val f z‖ ≤ ‖j‖
    rw [he i' z]
    exact norm_compactTestJetCoordEval_apply_le K q i' z j
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set W))
    (fun z _ => hd z) (fun z _ => hb z) (convex_univ (𝕜 := ℝ)) (mem_univ x) (mem_univ y)
  rw [sub_apply, ← he i y, ← he i x, mul_comm]
  exact h

variable [IsScalarTower ℝ ℂ F]

/-- Curry the first real derivative direction of a complex-linear jet operator. -/
private def curryJetOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (i : ℕ) :
    RealOperator (JetOperator X (W [×(i + 1)]→L[ℝ] F))
      (RealOperator W (JetOperator X (W [×i]→L[ℝ] F))) := by
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => W) F
  let eval (T : JetOperator X (W [×(i + 1)]→L[ℝ] F)) (v : W) :
      JetOperator X (W [×i]→L[ℝ] F) :=
    LinearMap.mkContinuous
      { toFun := fun j => c (T j) v
        map_add' := fun j k => by simp
        map_smul' := fun a j => by
          ext u
          simp [c, continuousMultilinearCurryLeftEquiv_apply] }
      (‖T‖ * ‖v‖) fun j => by
        change ‖c (T j) v‖ ≤ _
        rw [mul_right_comm]
        apply (c (T j)).le_of_opNorm_le
        rw [c.norm_map]
        exact T.le_opNorm j
  have heval (T : JetOperator X (W [×(i + 1)]→L[ℝ] F)) (v : W) :
      ‖eval T v‖ ≤ ‖T‖ * ‖v‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  let deriv (T : JetOperator X (W [×(i + 1)]→L[ℝ] F)) :
      RealOperator W (JetOperator X (W [×i]→L[ℝ] F)) :=
    LinearMap.mkContinuous
      { toFun := eval T
        map_add' := fun v w => by
          ext j u
          change c (T j) (v + w) u = (c (T j) v + c (T j) w) u
          rw [map_add]
        map_smul' := fun a v => by
          ext j u
          change c (T j) (a • v) u = (a • c (T j) v) u
          rw [map_smul] }
      ‖T‖ (heval T)
  exact LinearMap.mkContinuous
    { toFun := deriv
      map_add' := fun T S => by
        ext v j u
        change c ((T + S) j) v u = (c (T j) v + c (S j) v) u
        rw [add_apply, map_add, add_apply]
      map_smul' := fun a T => by
        ext v j u
        change c ((a • T) j) v u = (a • c (T j) v) u
        rw [smul_apply, map_smul, smul_apply] }
    1 fun T => by
      rw [one_mul]
      change ‖deriv T‖ ≤ ‖T‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (heval T)

private theorem curryJetOperator_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {i : ℕ} (T : JetOperator X (W [×(i + 1)]→L[ℝ] F)) (v : W) (j : X) :
    curryJetOperator (X := X) (W := W) (F := F) i T v j =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => W) F (T j) v := rfl

private theorem hasFDerivAt_compactTestJetCoordEval (K : Compacts W) (q : ℕ)
    (i : Fin (q + 1)) (hi : i.val + 1 < q) (x : W) :
    HasFDerivAt (compactTestJetCoordEval (F := F) K q i)
      (curryJetOperator (X := compactTestJetSpace (F := F) K q) (W := W) (F := F) i.val
        (compactTestJetCoordEval K q ⟨i.val + 1, by omega⟩ x)) x := by
  let i' : Fin (q + 1) := ⟨i.val + 1, by omega⟩
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.val + 1) => W) F
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _))
  intro j
  obtain ⟨f, hf⟩ := j.property
  have he (k : Fin (q + 1)) (z : W) :
      iteratedFDeriv ℝ k.val f z = compactTestJetCoordEval K q k z j := by
    change (compactTestJetCoordinates K q f) = j.val at hf
    exact (congrFun (compactTestJetCoordinates_apply K q k f) z).symm.trans
      (congrArg (fun v : CompactTestJetCoordinates W F q => v k z) hf)
  have hd (z : W) :
      HasFDerivAt (iteratedFDeriv ℝ i.val f)
        (c (compactTestJetCoordEval K q i' z j)) z := by
    rw [← he i' z]
    change HasFDerivAt (iteratedFDeriv ℝ i.val f) (fderiv ℝ (iteratedFDeriv ℝ i.val f) z) z
    exact (f.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast (show i.val < q by omega))
      z).hasFDerivAt
  have hb (z : W) (hz : z ∈ Metric.ball x ε) :
      ‖c (compactTestJetCoordEval K q i' z j) - c (compactTestJetCoordEval K q i' x j)‖ ≤
        ε * ‖j‖ := by
    rw [← c.map_sub, c.norm_map]
    let T : JetOperator (compactTestJetSpace (F := F) K q) (W [×i'.val]→L[ℝ] F) :=
      compactTestJetCoordEval K q i' z - compactTestJetCoordEval K q i' x
    change ‖T j‖ ≤ _
    apply T.le_of_opNorm_le
    exact (norm_compactTestJetCoordEval_sub_le K q i' hi x z).trans
      ((show ‖z - x‖ < ε by simpa only [Metric.mem_ball, dist_eq_norm] using hz).le)
  have h := (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hd z).hasFDerivWithinAt) hb (Metric.mem_ball_self hε) hy
  rw [sub_apply, sub_apply, curryJetOperator_apply, ← he i y, ← he i x, mul_right_comm]
  exact h

/-- Finite jet evaluation in operator norm is `C^m` when the controlled
order exceeds the coordinate order plus `m`. -/
theorem contDiff_compactTestJetCoordEval (K : Compacts W) (q m : ℕ) (i : Fin (q + 1))
    (hi : i.val + m < q) : ContDiff ℝ (m : ℕ∞ω) (compactTestJetCoordEval (F := F) K q i) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply (show LipschitzWith 1 (compactTestJetCoordEval (F := F) K q i) from
      LipschitzWith.of_dist_le_mul fun x y => by
        simpa [dist_eq_norm] using norm_compactTestJetCoordEval_sub_le (F := F) K q i
          (by simpa using hi) y x).continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h x := hasFDerivAt_compactTestJetCoordEval (F := F) K q i (by omega) x
    refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
    have he := funext fun x => (h x).fderiv
    rw [he]
    let i' : Fin (q + 1) := ⟨i.val + 1, by omega⟩
    have hi' : i'.val + m < q := by
      change i.val + 1 + m < q
      omega
    let c := curryJetOperator (X := compactTestJetSpace (F := F) K q) (W := W) (F := F) i.val
    have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (m : ℕ∞ω))
      (E := JetOperator (compactTestJetSpace (F := F) K q) (W [×(i.val + 1)]→L[ℝ] F))
      (F := RealOperator W (JetOperator (compactTestJetSpace (F := F) K q) (W [×i.val]→L[ℝ] F)))
      c
    have hnext := ih i' hi'
    exact hc.comp hnext

/-- Point evaluation considered in the operator norm on finite test jets. -/
def compactTestJetPointEval (K : Compacts W) (q : ℕ) (x : W) :
    CompactTestJetOperator (F := F) K q F :=
  compactTestJetEval K q x

omit [IsScalarTower ℝ ℂ F] in
@[simp]
theorem compactTestJetPointEval_apply (K : Compacts W) (q : ℕ) (x : W)
    (j : compactTestJetSpace (F := F) K q) :
    compactTestJetPointEval K q x j = compactTestJetEval K q x j := rfl

/-- Point evaluation of finite jets of order `q` is `C^m` in the operator
norm for `m < q`. -/
theorem contDiff_compactTestJetEval (K : Compacts W) (q m : ℕ) (hm : m < q) :
    ContDiff ℝ (m : ℕ∞ω) (compactTestJetPointEval (F := F) K q) := by
  let e : (W [×0]→L[ℝ] F) →L[ℂ] F :=
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuousMultilinearCurryFin0 ℝ W F).continuous }
  let l : RealOperator (CompactTestJetOperator (F := F) K q (W [×0]→L[ℝ] F))
      (CompactTestJetOperator (F := F) K q F) :=
    LinearMap.mkContinuous
      { toFun := e.comp
        map_add' := fun T S => by
          ext j
          simp
        map_smul' := fun a T => by
          ext j
          simp only [RingHom.id_apply, ContinuousLinearMap.comp_apply, smul_apply]
          exact (e.restrictScalars ℝ).map_smul a (T j) }
      ‖e‖ (fun T => ContinuousLinearMap.opNorm_comp_le e T)
  have hl := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (m : ℕ∞ω))
    (E := CompactTestJetOperator (F := F) K q (W [×0]→L[ℝ] F))
    (F := CompactTestJetOperator (F := F) K q F) l
  have h := contDiff_compactTestJetCoordEval (F := F) K q m 0 (by simpa using hm)
  exact hl.comp h

end Langlands.Analysis
