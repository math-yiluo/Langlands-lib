import Langlands.AbelianScheme.ComplexFamilyExponential
import Langlands.AbelianScheme.ComplexExponentialObjects
import Mathlib.Analysis.Complex.Cardinality

/-! # Comparison of the fibre exponentials with complex exponentials -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Set Filter Topology Metric
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

attribute [local instance] rationalSchemeTopology

/-- A discrete additive subgroup of a normed group meets a ball around `0` only in `0`. -/
theorem exists_ball_discrete {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    [DiscreteTopology L] : ∃ δ > 0, ∀ v ∈ L, ‖v‖ < δ → v = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
  refine ⟨δ, hδ, fun v hv hvδ => ?_⟩
  have hm : (⟨v, hv⟩ : L) ∈ ball (0 : L) δ := by
    rw [mem_ball]
    change dist v 0 < δ
    rwa [dist_zero_right]
  exact congrArg Subtype.val (h hm)

variable {S : Over ComplexBase} {A : AbelianScheme S.left} {q : RationalPoint ℂ S}
variable (e : ComplexExponential (complexAbelianFiber A q))

/-! ## The complex exponential of a fibre in the total space -/

/-- The point of the total space given by the complex exponential of the fibre over `q`. -/
def expPoint (w : Fin e.dimension → ℂ) : RationalPoint ℂ (complexAbelianTotal A) :=
  complexAbelianFiberPoint A q (e.exp w)

theorem expPoint_proj (w : Fin e.dimension → ℂ) : expPoint e w ≫ proj A = q :=
  fiberPoint_proj A q _

theorem expPoint_zero : expPoint e 0 = q ≫ zeroSec A := by
  rw [expPoint, map_zero, fiberPoint_zero]

theorem continuous_expPoint : Continuous (expPoint e) :=
  (continuous_fiberPoint A q).comp e.quotient.continuous

/-- The complex exponential is a regular `C²` family of points of the fibre. -/
theorem regularC2At_exp (x : Fin e.dimension → ℂ) :
    RegularC2At (fun w => (e.exp w).toMul) x := by
  refine ⟨e.quotient.continuous.continuousAt, fun U a hU => ?_⟩
  have h := (e.analyticAt x U a hU).contDiffAt (n := 2)
  simp only [complexLocalValue_eq] at h
  exact h

theorem regularC2At_expPoint (x : Fin e.dimension → ℂ) : RegularC2At (expPoint e) x :=
  ((regularC2At_exp e x).comp_hom (fiberIncl A q)).congr
    (Eventually.of_forall fun w => (fiberPoint_eq A q (e.exp w)).symm)

variable {p : RationalPoint ℂ S} {D : ChartData A p}

namespace ChartData.Window

variable (W : D.Window)

/-! ## The logarithm of the complex exponential -/

/-- The fibre coordinate, read through the local logarithm, of the complex exponential. -/
def logExp (w : Fin e.dimension → ℂ) : D.K := W.lg (expPoint e w)

variable {e}

theorem eventually_mem_tball (hq : q ∈ W.qball) :
    ∀ᶠ w in 𝓝 (0 : Fin e.dimension → ℂ), expPoint e w ∈ W.tball :=
  (continuous_expPoint e).continuousAt.preimage_mem_nhds
    (by rw [expPoint_zero]; exact W.isOpen_tball.mem_nhds (W.zeroSec_mem_tball hq))

theorem logExp_zero (hq : q ∈ W.qball) : W.logExp e 0 = 0 := by
  rw [logExp, expPoint_zero, W.lg_zeroSec hq]

theorem continuousAt_logExp (hq : q ∈ W.qball) : ContinuousAt (W.logExp e) 0 := by
  have h1 : ContinuousAt W.lg (expPoint e 0) := by
    rw [expPoint_zero]
    exact W.continuousOn_lg.continuousAt (W.isOpen_tball.mem_nhds (W.zeroSec_mem_tball hq))
  exact ContinuousAt.comp (g := W.lg) (f := expPoint e) h1 (continuous_expPoint e).continuousAt

theorem exp_logExp (hq : q ∈ W.qball) {w : Fin e.dimension → ℂ} (hw : expPoint e w ∈ W.tball) :
    ‖W.logExp e w‖ ≤ W.r / 16 ∧ W.exp q (W.logExp e w) = e.exp w := by
  obtain ⟨h1, h2⟩ := W.exp_lg hq hw (expPoint_proj e w)
  exact ⟨h1, h2.trans (toFiber_fiberPoint A q _)⟩

/-- A ball on which the logarithm of the complex exponential is small and inverts the fibre
exponential. -/
def GoodRadius (e : ComplexExponential (complexAbelianFiber A q)) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ w : Fin e.dimension → ℂ, ‖w‖ < ρ →
    ‖W.logExp e w‖ ≤ W.r / 32 ∧ W.exp q (W.logExp e w) = e.exp w

theorem exists_goodRadius (hq : q ∈ W.qball) : ∃ ρ, W.GoodRadius e ρ := by
  have hr := W.uniform.r_pos
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin e.dimension → ℂ),
      W.logExp e w ∈ closedBall (0 : D.K) (W.r / 32) :=
    (W.continuousAt_logExp hq).preimage_mem_nhds
      (by rw [W.logExp_zero hq]; exact closedBall_mem_nhds _ (by positivity))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (W.eventually_mem_tball hq))
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  obtain ⟨ha, hb⟩ := @h w (by rwa [dist_zero_right])
  exact ⟨mem_closedBall_zero_iff.1 ha, (W.exp_logExp hq hb).2⟩

theorem logExp_add (hq : q ∈ W.qball) {ρ : ℝ} (hρ : W.GoodRadius e ρ)
    {v w : Fin e.dimension → ℂ} (hv : ‖v‖ < ρ) (hw : ‖w‖ < ρ) (hvw : ‖v + w‖ < ρ) :
    W.logExp e (v + w) = W.logExp e v + W.logExp e w := by
  have hr := W.uniform.r_pos
  obtain ⟨h1, h2⟩ := hρ.2 v hv
  obtain ⟨h3, h4⟩ := hρ.2 w hw
  obtain ⟨h5, h6⟩ := hρ.2 (v + w) hvw
  refine W.exp_injOn hq (by linarith) ((norm_add_le _ _).trans (by linarith)) ?_
  rw [h6, W.exp_add hq, h2, h4, map_add]

theorem logExp_nsmul (hq : q ∈ W.qball) {ρ : ℝ} (hρ : W.GoodRadius e ρ)
    {x : Fin e.dimension → ℂ} (hx : ‖x‖ < ρ) (k : ℕ) (hk : ‖(k : ℂ) • x‖ < ρ) :
    W.logExp e ((k : ℂ) • x) = k • W.logExp e x := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_smul, zero_smul, W.logExp_zero hq]
  | succ k ih =>
    have hk' : ‖(k : ℂ) • x‖ < ρ := by
      rw [norm_natCast_smul] at hk ⊢
      have : (k : ℝ) * ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg x)
      linarith
    have e1 : ((k + 1 : ℕ) : ℂ) • x = (k : ℂ) • x + x := by
      push_cast
      rw [add_smul, one_smul]
    rw [e1, W.logExp_add hq hρ hk' hx (by rw [← e1]; exact hk), ih hk', succ_nsmul]

/-! ## The comparison map -/

theorem differentiableAt_logExp (hq : q ∈ W.qball) : DifferentiableAt ℂ (W.logExp e) 0 := by
  have hr := W.uniform.r_pos
  obtain ⟨_, h2⟩ := W.mem_target _ hq.2 (0 : D.K) (by rw [norm_zero]; exact hr.le)
  have hmem : expPoint e 0 ∈ D.cA.source := by
    rw [expPoint_zero]
    exact (W.zeroSec_mem_tball hq).1.1
  have h1 : ContDiffAt ℂ 2 (fun w => D.cA.toCoord (expPoint e w)) 0 :=
    (regularC2At_expPoint e 0).contDiffAt_toCoord D.cA hmem
  have hz : D.cA.toCoord (expPoint e 0) = D.sub.chart.symm (D.cS.toCoord q, 0) := by
    rw [expPoint_zero, W.zeroSec_eq_Pt hq]
    exact D.cA.toCoord_ofCoord h2
  have h3 : ContDiffAt ℂ 2 D.sub.chart (D.cA.toCoord (expPoint e 0)) := by
    rw [hz]
    exact W.contDiffAt_chart _ hq.2 0 (by rw [norm_zero]; exact hr.le)
  have hy : DifferentiableAt ℂ (fun w => (D.crd (expPoint e w)).2) 0 :=
    (ContDiffAt.comp (g := Prod.snd)
      (f := fun w => D.sub.chart (D.cA.toCoord (expPoint e w))) (0 : Fin e.dimension → ℂ)
      contDiffAt_snd (ContDiffAt.comp (g := D.sub.chart)
        (f := fun w => D.cA.toCoord (expPoint e w)) (0 : Fin e.dimension → ℂ) h3 h1)).differentiableAt
      two_ne_zero
  have hy0 : (D.crd (expPoint e 0)).2 = 0 := by
    rw [expPoint_zero, W.zeroSec_eq_Pt hq, W.crd_Pt hq.2 (by rw [norm_zero]; exact hr.le)]
  have hL : DifferentiableAt ℂ (localLog D.law W.r (D.cS.toCoord q))
      ((fun w => (D.crd (expPoint e w)).2) 0) := by
    change DifferentiableAt ℂ _ (D.crd (expPoint e 0)).2
    rw [hy0]
    exact W.uniform.differentiableAt_localLog_zero hq.2
  refine (hL.comp (0 : Fin e.dimension → ℂ) hy).congr_of_eventuallyEq ?_
  filter_upwards [W.eventually_mem_tball hq] with w hw
  change localLog D.law W.r (D.crd (expPoint e w)).1 (D.crd (expPoint e w)).2 = _
  rw [D.crd_fst hw.1.1, expPoint_proj]
  rfl

/-- The comparison map: the derivative at `0` of the logarithm of the complex exponential. -/
def cmp (e : ComplexExponential (complexAbelianFiber A q)) :
    (Fin e.dimension → ℂ) →L[ℂ] D.K :=
  fderiv ℂ (W.logExp e) 0

theorem logExp_eq_cmp (hq : q ∈ W.qball) {ρ : ℝ} (hρ : W.GoodRadius e ρ)
    {w : Fin e.dimension → ℂ} (hw : ‖w‖ < ρ) : W.logExp e w = W.cmp e w := by
  have hd := (W.differentiableAt_logExp (e := e) hq).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε' : 0 < ε / (‖w‖ + 1) := by positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hd.def hε')
  obtain ⟨N, hN, hNb⟩ := exists_nat_bound (x := ‖w‖ + 1) (c := δ) hδ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hxn : ‖(N : ℂ)⁻¹ • w‖ = ‖w‖ / N := norm_natCast_inv_smul N w
  have hx : ‖(N : ℂ)⁻¹ • w‖ < δ := by
    rw [hxn, div_lt_iff₀ hNr]
    linarith
  have hxρ : ‖(N : ℂ)⁻¹ • w‖ < ρ := by
    rw [hxn]
    exact (div_le_self (norm_nonneg w) (Nat.one_le_cast.2 hN)).trans_lt hw
  have hNw : (N : ℂ) • ((N : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]
  have h1 : W.logExp e w = N • W.logExp e ((N : ℂ)⁻¹ • w) := by
    have := W.logExp_nsmul hq hρ hxρ N (by rw [hNw]; exact hw)
    rwa [hNw] at this
  have h2 : W.cmp e w = N • W.cmp e ((N : ℂ)⁻¹ • w) := by
    conv_lhs => rw [← hNw]
    rw [map_smul, Nat.cast_smul_eq_nsmul]
  have hb' := @hb ((N : ℂ)⁻¹ • w) (by rwa [dist_zero_right])
  rw [zero_add, W.logExp_zero hq, sub_zero, hxn] at hb'
  rw [dist_eq_norm, h1, h2, ← nsmul_sub, ← Nat.cast_smul_eq_nsmul ℂ, norm_natCast_smul]
  calc (N : ℝ) * ‖W.logExp e ((N : ℂ)⁻¹ • w) - W.cmp e ((N : ℂ)⁻¹ • w)‖
      ≤ N * (ε / (‖w‖ + 1) * (‖w‖ / N)) := mul_le_mul_of_nonneg_left hb' hNr.le
    _ = ε * (‖w‖ / (‖w‖ + 1)) := by field_simp
    _ ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
    _ = ε := mul_one ε

theorem exp_cmp (hq : q ∈ W.qball) (w : Fin e.dimension → ℂ) :
    W.exp q (W.cmp e w) = e.exp w := by
  obtain ⟨ρ, hρ⟩ := W.exists_goodRadius (e := e) hq
  obtain ⟨N, hN, hNb⟩ := exists_nat_bound (x := ‖w‖ + 1) (c := ρ) hρ.1
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hx : ‖(N : ℂ)⁻¹ • w‖ < ρ := by
    rw [norm_natCast_inv_smul, div_lt_iff₀ hNr]
    linarith
  have hNw : (N : ℂ) • ((N : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]
  calc W.exp q (W.cmp e w) = W.exp q (W.cmp e ((N : ℂ) • ((N : ℂ)⁻¹ • w))) := by rw [hNw]
    _ = N • W.exp q (W.cmp e ((N : ℂ)⁻¹ • w)) := by
        rw [map_smul, Nat.cast_smul_eq_nsmul, ← W.expHom_apply hq, map_nsmul, W.expHom_apply]
    _ = N • e.exp ((N : ℂ)⁻¹ • w) := by
        rw [← W.logExp_eq_cmp hq hρ hx, (hρ.2 _ hx).2]
    _ = e.exp w := by rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, hNw]

theorem cmp_injective (hq : q ∈ W.qball) : Function.Injective (W.cmp e) := by
  refine (injective_iff_map_eq_zero (W.cmp e)).2 fun w hw => ?_
  by_contra hw0
  obtain ⟨δ, hδ, hker⟩ := exists_ball_discrete e.periodLattice
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have htpos : 0 < δ / (2 * ‖w‖) := by positivity
  have ht : ((δ / (2 * ‖w‖) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
  have hmem : ((δ / (2 * ‖w‖) : ℝ) : ℂ) • w ∈ e.periodLattice := by
    change e.exp (((δ / (2 * ‖w‖) : ℝ) : ℂ) • w) = 0
    rw [← W.exp_cmp hq, map_smul, hw, smul_zero, W.exp_zero hq]
  have hnorm : ‖((δ / (2 * ‖w‖) : ℝ) : ℂ) • w‖ < δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp
    rw [this]
    linarith
  exact hw0 ((smul_eq_zero.1 (hker _ hmem hnorm)).resolve_left ht)

theorem countable_ker (hq : q ∈ W.qball) : {k : D.K | W.exp q k = 0}.Countable := by
  have hr := W.uniform.r_pos
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun k : D.K => ball k (W.r / 32)) ?_
    (fun _ _ => isOpen_ball) (fun k _ => ⟨k, mem_ball_self (by positivity)⟩)
  intro a ha b hb hab
  rw [Set.mem_ofPred_eq] at ha hb
  show Disjoint (ball a (W.r / 32)) (ball b (W.r / 32))
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hab
  rw [mem_ball, dist_eq_norm] at hxa hxb
  have h1 : ‖a - b‖ ≤ W.r / 16 := by
    calc ‖a - b‖ = ‖(x - b) - (x - a)‖ := by congr 1; abel
      _ ≤ ‖x - b‖ + ‖x - a‖ := norm_sub_le _ _
      _ ≤ W.r / 16 := by linarith
  have h2 : W.exp q (a - b) = 0 := by
    rw [← W.expHom_apply hq, map_sub, W.expHom_apply, W.expHom_apply, ha, hb, sub_zero]
  exact sub_eq_zero.1 (W.exp_eq_zero_of_small hq h1 h2)

theorem cmp_surjective (hq : q ∈ W.qball) : Function.Surjective (W.cmp e) := by
  intro k₁
  by_contra hk₁
  have hlt : LinearMap.range (W.cmp e : (Fin e.dimension → ℂ) →ₗ[ℂ] D.K) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => hk₁ ?_
    have : k₁ ∈ LinearMap.range (W.cmp e : (Fin e.dimension → ℂ) →ₗ[ℂ] D.K) :=
      h ▸ Submodule.mem_top
    exact LinearMap.mem_range.1 this
  obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ℓ k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.ext h)
  have hsub : (Set.univ : Set ℂ) ⊆ ℓ '' {k : D.K | W.exp q k = 0} := by
    intro c _
    have hk : ℓ ((c / ℓ k₀) • k₀) = c := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk₀]
    obtain ⟨w, hw⟩ := e.quotient.surjective (W.exp q ((c / ℓ k₀) • k₀))
    refine ⟨(c / ℓ k₀) • k₀ - W.cmp e w, ?_, ?_⟩
    · show W.exp q ((c / ℓ k₀) • k₀ - W.cmp e w) = 0
      rw [← W.expHom_apply hq, map_sub, W.expHom_apply, W.expHom_apply, W.exp_cmp hq, hw,
        sub_self]
    · have : ℓ (W.cmp e w) = 0 :=
        LinearMap.mem_ker.1 (hle (LinearMap.mem_range_self _ w))
      rw [map_sub, this, sub_zero, hk]
  exact not_countable_complex (((W.countable_ker hq).image ℓ).mono hsub)

/-- The comparison of a complex exponential of the fibre over `q` with the fibre exponential. -/
def cmpEquiv (hq : q ∈ W.qball) (e : ComplexExponential (complexAbelianFiber A q)) :
    (Fin e.dimension → ℂ) ≃ₗ[ℂ] D.K :=
  LinearEquiv.ofBijective (W.cmp e : (Fin e.dimension → ℂ) →ₗ[ℂ] D.K)
    ⟨W.cmp_injective hq, W.cmp_surjective hq⟩

theorem exp_cmpEquiv (hq : q ∈ W.qball) (w : Fin e.dimension → ℂ) :
    W.exp q (W.cmpEquiv hq e w) = e.exp w :=
  W.exp_cmp hq w

theorem mem_periodLattice_iff (hq : q ∈ W.qball) (w : Fin e.dimension → ℂ) :
    w ∈ e.periodLattice ↔ W.exp q (W.cmpEquiv hq e w) = 0 := by
  rw [W.exp_cmpEquiv hq]
  exact Iff.rfl

end ChartData.Window

end Langlands.AbelianScheme.ComplexFamily
