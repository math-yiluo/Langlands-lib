import Langlands.Representation.RealReductive.WeylDiscriminantComplexChartsStatement
import Langlands.Representation.RealReductive.ProductExponentialHaarBoundProof
import Langlands.Representation.RealReductive.ComplexCoordinateNormalizationProof
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic

open MeasureTheory Topology Filter Set

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace ComplexChart

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}

private theorem smooth {p : E → F}
    (hp : ∀ l : Module.Dual ℝ F, (fun y => l (p y)) ∈ polynomialFunctions E) :
    ContDiff ℝ 1 p := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have he : ContDiff ℝ 1 (e ∘ p) := by
    refine contDiff_pi.mpr fun i => contDiff_iff_contDiffAt.mpr fun x => ?_
    let l := (LinearMap.proj i).comp e.toLinearEquiv.toLinearMap
    exact (analyticOnNhd_comp_of_mem_polynomialFunctions (s := univ)
      analyticOnNhd_id (hp l) x (mem_univ _)).contDiffAt
  simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.contDiff.comp he

private def joint (U : F →ₗ[ℝ] F) (V : F →ₗ[ℝ] (Fin m → ℝ)) :
    (F × (Fin m → ℝ)) →ₗ[ℝ] (F × (Fin m → ℝ)) :=
  (U.prod V).comp (LinearMap.fst _ _ _)

private theorem joint_injective {p : E → F} (hp : ContDiff ℝ 1 p)
    {u : (Fin m → ℝ) → E} (hu : ContDiffAt ℝ 1 u 0)
    (U : F →ₗ[ℝ] F) (V : F →ₗ[ℝ] (Fin m → ℝ))
    (hk : ∀ v, U (fderiv ℝ p (u 0) v) = 0 → ∃ w, fderiv ℝ u 0 w = v)
    (hd : LinearMap.det (V.comp ((fderiv ℝ p (u 0)).toLinearMap.comp
      (fderiv ℝ u 0).toLinearMap)) ≠ 0) :
    ∀ᶠ t in 𝓝 0, Function.Injective
      (joint U V ∘ fderiv ℝ (fun y => (p y, (0 : Fin m → ℝ))) (u t)) := by
  let L := (U.prod V).toContinuousLinearMap
  let T := V.comp ((fderiv ℝ p (u 0)).toLinearMap.comp (fderiv ℝ u 0).toLinearMap)
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp
    (Classical.byContradiction fun h => hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  have hi : Function.Injective (L.comp (fderiv ℝ p (u 0))) := by
    intro x y he
    have hz : L (fderiv ℝ p (u 0) (x - y)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact he
    obtain ⟨w, hw⟩ := hk _ (congrArg Prod.fst hz)
    have hw' : T w = 0 := by
      change V (fderiv ℝ p (u 0) (fderiv ℝ u 0 w)) = 0
      rw [hw]
      exact congrArg Prod.snd hz
    rw [hinj (hw'.trans (map_zero T).symm), map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  have hc : ContinuousAt (fun t => L.comp (fderiv ℝ p (u t))) 0 :=
    continuousAt_const.clm_comp ((hp.continuous_fderiv one_ne_zero).continuousAt.comp hu.continuousAt)
  have hall : ∀ᶠ t in 𝓝 0, Function.Injective (L.comp (fderiv ℝ p (u t))) :=
    hc.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hi)
  filter_upwards [hall] with t ht
  rw [((hp.differentiable one_ne_zero (u t)).hasFDerivAt.prodMk
    (hasFDerivAt_const (0 : Fin m → ℝ) (u t))).fderiv]
  exact ht

private theorem bounds (r m n : ℕ) {b C H : ℝ} (hb : 0 ≤ b) (hC : 0 < C) (hH : 0 < H) :
    r * (H * (n + 1 : ℝ)^m) ≤ (r * H + C * H) * (n + 1 : ℝ)^(b + m) ∧
    C * (n + 1 : ℝ)^b * H ≤ (r * H + C * H) * (n + 1 : ℝ)^(b + m) := by
  have hn : (1 : ℝ) ≤ n + 1 := by simp
  constructor
  · rw [← mul_assoc, ← Real.rpow_natCast]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity) (by positivity)
  · rw [mul_right_comm]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hn (by simp)) (by positivity) (by positivity)

end ComplexChart

open ComplexChart

private theorem scaled_bound {X S C H D Z A W : ℝ} (hs : 0 < S) (hc : 0 ≤ C)
    (hw : 0 ≤ W) (ha : 0 ≤ A) (hx : X * S < C * Z * W) (hz : Z ≤ H * A * S)
    (hd : C * H ≤ D) : X < D * A * W := by
  apply lt_of_mul_lt_mul_right _ hs.le
  refine hx.trans_le ?_
  calc
    C * Z * W ≤ C * (H * A * S) * W := by gcongr
    _ = C * H * A * W * S := by ring
    _ ≤ _ := by gcongr

/-- The complex coordinate criterion gives real charts by selecting and
rescaling rows of the complex matrix of first derivatives. -/
theorem weylDiscriminantComplexCharts
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    WeylDiscriminantComplexChartsStatement R := by
  intro h d hchart μ hμ
  obtain ⟨E, F, _, _, _, _, _, _, p, π, hp, m, r, B, a, U, q, C, b, hC, hb, H⟩ := hchart
  obtain ⟨K, hK, hφ⟩ := productExponentialHaarBound (R.zeroReductive h) μ hμ m a
  obtain ⟨J, hJ, hQ⟩ := complexCoordinateNormalization m B
  have hp' := smooth hp
  refine ⟨E, F × (Fin m → ℝ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun y => (p y, 0), π,
    fun l => hp (l.comp (LinearMap.inl ℝ F (Fin m → ℝ))), m, K, r * J + C * J, b + m,
    hK, by positivity, by positivity, fun n => ?_⟩
  obtain ⟨k, Q, hk, hQ'⟩ := hQ n
  obtain ⟨hcount, hscale⟩ := bounds r m n hb hC hJ
  let e := Fintype.equivFin (Fin r × Fin k)
  let L := fun i j => joint (U i) ((Q j).comp (q i))
  refine ⟨_, fun l => L (e.symm l).1 (e.symm l).2, fun _ y => (0, y), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r)).trans hcount
  intro x hx hn
  obtain ⟨i, u, s, hu, he, ht, hs, hlog, hy, hdet⟩ := H n x hx hn
  let T := (q i).comp ((fderiv ℝ p (u 0)).toLinearMap.comp (fderiv ℝ u 0).toLinearMap)
  obtain ⟨j, hj, hz⟩ := hQ' T _ s hs hlog hy
  let V := (Q j).comp (q i)
  have hbound := scaled_bound (Finset.prod_pos fun i _ => hs i) (by positivity)
    (Real.sqrt_nonneg _) (abs_nonneg _) hdet hz hscale
  have hne : LinearMap.det ((Q j).comp T) ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero, mul_zero, zero_mul] at hbound
    exact (RealReductiveGroup.sphericalXi_pos d (x : G)).asymm hbound
  obtain ⟨hc, hzero, ho, hm⟩ := hφ x
  let ψ := fun t => V (p (u t))
  refine ⟨e (i,j), _, ψ, hc, hzero, ho, hm, ?_, hj, ?_, ?_⟩
  · simp only [e.symm_apply_apply]
    filter_upwards [he, joint_injective hp' hu (U i) V ht hne] with t h₁ h₂
    exact ⟨u t, h₁.1, Prod.ext h₁.2 rfl, h₂⟩
  · exact V.toContinuousLinearMap.contDiff.contDiffAt.comp 0 (hp'.contDiffAt.comp 0 hu)
  · have hd : fderiv ℝ ψ 0 = V.toContinuousLinearMap.comp
        ((fderiv ℝ p (u 0)).comp (fderiv ℝ u 0)) :=
      (V.toContinuousLinearMap.hasFDerivAt.comp 0
        (((hp'.differentiable one_ne_zero (u 0)).hasFDerivAt).comp 0
          (hu.differentiableAt one_ne_zero).hasFDerivAt)).fderiv
    rw [hd]
    exact hbound

end Langlands.RealReductive
