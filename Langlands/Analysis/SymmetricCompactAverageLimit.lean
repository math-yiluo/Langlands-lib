import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Limits of normalized translates with reflected averaging kernels -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

/-- The logarithm of the integral of `exp f` against a weight on a compact space. -/
def logIntegralExp (w f : K → ℝ) : ℝ :=
  Real.log (∫ k, w k * Real.exp (f k) ∂ν)

omit [ν.IsOpenPosMeasure] in
private theorem integrable_of_continuous {f : K → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem weightedIntegralExp_pos [Nonempty K] {w a : K → ℝ} (hw : Continuous w)
    (hwp : ∀ k, 0 < w k) (ha : Continuous a) :
    0 < ∫ k, w k * Real.exp (a k) ∂ν := by
  have hc := hw.mul ha.rexp
  have hn (k : K) : 0 < w k * Real.exp (a k) := mul_pos (hwp k) (Real.exp_pos _)
  refine (integral_nonneg (fun k => (hn k).le)).lt_of_ne' fun hz => ?_
  have hzero := (integral_eq_zero_iff_of_nonneg (fun k => (hn k).le)
    (integrable_of_continuous ν hc)).mp hz
  exact (hn (Classical.choice ‹Nonempty K›)).ne'
    (congrFun (Measure.eq_of_ae_eq hzero hc continuous_const) _)

theorem abs_logIntegralExp_sub_le [Nonempty K] {w f g : K → ℝ} (hw : Continuous w)
    (hwp : ∀ k, 0 < w k) (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hle : ∀ k, |f k - g k| ≤ ε) :
    |logIntegralExp ν w f - logIntegralExp ν w g| ≤ ε := by
  have hi {a : K → ℝ} (ha : Continuous a) : Integrable (fun k => w k * Real.exp (a k)) ν :=
    integrable_of_continuous ν (hw.mul ha.rexp)
  have hp {a : K → ℝ} (ha : Continuous a) :
      0 < ∫ k, w k * Real.exp (a k) ∂ν := weightedIntegralExp_pos ν hw hwp ha
  have compare {a b : K → ℝ} (ha : Continuous a) (hb : Continuous b)
      (h : ∀ k, a k - b k ≤ ε) : logIntegralExp ν w a - logIntegralExp ν w b ≤ ε := by
    have hle' : (∫ k, w k * Real.exp (a k) ∂ν) ≤
        Real.exp ε * ∫ k, w k * Real.exp (b k) ∂ν := by
      rw [← integral_const_mul]
      apply integral_mono (hi ha) ((hi hb).const_mul _) fun k => ?_
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h k])) (hwp k).le
    unfold logIntegralExp
    have hlog := Real.strictMonoOn_log.monotoneOn (hp ha) (mul_pos (Real.exp_pos _) (hp hb)) hle'
    rw [Real.log_mul (Real.exp_pos _).ne' (hp hb).ne', Real.log_exp] at hlog
    linarith
  exact abs_sub_le_iff.mpr ⟨compare hf hg (fun k => (abs_sub_le_iff.mp (hle k)).1),
    compare hg hf (fun k => (abs_sub_le_iff.mp (hle k)).2)⟩

variable {E : Type*} [NormedAddCommGroup E]

private def translate (f : E → ℝ) (x : E) : E → ℝ := fun y => f (x + y) - f x

private theorem compact_limit_rigidity
    (ψ : E → K → E) (w : E → K → ℝ)
    (hψ : ∀ z, Continuous (ψ z)) (hw : ∀ z, Continuous (w z))
    (hpos : ∀ z k, 0 < w z k) (hmass : ∀ z, ∫ k, w z k ∂ν = 1)
    (hcover : ∀ z, ∃ k, ψ z k = z)
    (hreflect : ∀ z (F : E → ℝ), Continuous F → (∀ x, 0 ≤ F x) →
      (∫ k, w z k * F (-ψ z k) ∂ν) = ∫ k, w (-z) k * F (ψ (-z) k) ∂ν)
    (L : Set (E → ℝ)) (hL : IsCompact L)
    (hcont : ∀ f ∈ L, Continuous f) (hzero : ∀ f ∈ L, f 0 = 0)
    (hshift : ∀ f ∈ L, ∀ x, translate f x ∈ L)
    (hmean : ∀ f ∈ L, ∀ x z, (∫ k, w z k * Real.exp (f (x + ψ z k)) ∂ν) = Real.exp (f x)) :
    ∀ f ∈ L, f = 0 := by
  classical
  let good : Set (Set (E → ℝ)) :=
    {S | IsCompact S ∧ S.Nonempty ∧ S ⊆ L ∧ ∀ f ∈ S, ∀ x, translate f x ∈ S}
  have minimize (S : Set (E → ℝ)) (hS : S ∈ good) :
      ∃ T, T ⊆ S ∧ Minimal (· ∈ good) T := by
    apply zorn_superset_nonempty good _ S hS
    intro c hc hchain hne
    have : Nonempty c := hne.coe_sort
    have hcp : ∀ U ∈ c, IsCompact U := fun U hU => (hc hU).1
    have hcl : IsClosed (⋂₀ c) := isClosed_sInter fun U hU => (hcp U hU).isClosed
    obtain ⟨U, hU⟩ := hne
    have hsub : ⋂₀ c ⊆ U := sInter_subset_of_mem hU
    have hdir : DirectedOn (· ⊇ ·) c := fun V hV W hW =>
      (hchain.total hV hW).elim (fun h => ⟨V, hV, Subset.rfl, h⟩) (fun h => ⟨W, hW, h, Subset.rfl⟩)
    refine ⟨⋂₀ c, ⟨(hcp U hU).of_isClosed_subset hcl hsub, ?_, hsub.trans (hc hU).2.2.1, ?_⟩,
      fun _ hV => sInter_subset_of_mem hV⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun V hV => (hc hV).2.1) hcp (fun V hV => (hcp V hV).isClosed)
    · exact fun f hf x => mem_sInter.mpr fun V hV => (hc hV).2.2.2 f (mem_sInter.mp hf V hV) x
  have maximizers (S : Set (E → ℝ)) (hS : S ∈ good) (z : E) :
      ∃ M : ℝ, (∀ f ∈ S, f z ≤ M) ∧ {f ∈ S | f z = M} ∈ good := by
    obtain ⟨f₀, hf₀, hmax⟩ := hS.1.exists_isMaxOn hS.2.1 (continuous_apply z).continuousOn
    let M := f₀ z
    refine ⟨M, fun f hf => hmax hf, ⟨hS.1.inter_right (isClosed_eq (continuous_apply z) continuous_const),
      ⟨f₀, hf₀, rfl⟩, fun _ hf => hS.2.2.1 hf.1, ?_⟩⟩
    rintro f ⟨hf, htop⟩ x
    refine ⟨hS.2.2.2 f hf x, ?_⟩
    have hbound (y : E) : f (y + z) - f y ≤ M := hmax (hS.2.2.2 f hf y)
    let gap (y : E) := Real.exp M * Real.exp (f y) - Real.exp (f (y + z))
    have hgap (y : E) : 0 ≤ gap y := by
      dsimp [gap]
      rw [← Real.exp_add, sub_nonneg]
      exact Real.exp_le_exp.mpr (by linarith [hbound y])
    have hcf := hcont f (hS.2.2.1 hf)
    let P (k : K) := w x k * gap (ψ x k)
    have hP : Continuous P := by
      apply (hw x).mul
      exact ((continuous_const.mul (hcf.comp (hψ x)).rexp).sub
        (hcf.comp ((hψ x).add_const z)).rexp)
    have hleft := hmean f (hS.2.2.1 hf) 0 x
    have hright := hmean f (hS.2.2.1 hf) z x
    have hi : ∫ k, P k ∂ν = 0 := by
      have h₁ : Continuous (fun k => w x k * Real.exp (f (ψ x k))) :=
        (hw x).mul (hcf.comp (hψ x)).rexp
      have h₂ : Continuous (fun k => w x k * Real.exp (f (ψ x k + z))) :=
        (hw x).mul (hcf.comp ((hψ x).add_const z)).rexp
      simp only [zero_add, hzero f (hS.2.2.1 hf), Real.exp_zero] at hleft
      simp only [add_comm z, htop] at hright
      simp only [P, gap, mul_sub, mul_left_comm (w x _), integral_sub
        ((integrable_of_continuous ν h₁).const_mul _) (integrable_of_continuous ν h₂),
        integral_const_mul, hleft, hright, mul_one, sub_self]
    have hP₀ : P = 0 := Measure.eq_of_ae_eq
      ((integral_eq_zero_iff_of_nonneg (fun k => mul_nonneg (hpos x k).le (hgap (ψ x k)))
        (integrable_of_continuous ν hP)).mp hi) hP continuous_const
    obtain ⟨k, hk⟩ := hcover x
    have hz : gap x = 0 := by
      have he := congrFun hP₀ k
      change w x k * gap (ψ x k) = 0 at he
      rw [hk] at he
      exact (mul_eq_zero.mp he).resolve_left (hpos x k).ne'
    change f (x + z) - f x = M
    dsimp [gap] at hz
    rw [← Real.exp_add, sub_eq_zero] at hz
    linarith [Real.exp_injective hz]
  have character_zero (f : E → ℝ) (hf : f ∈ L) (hadd : ∀ x y, f (x + y) = f x + f y) :
      f = 0 := by
    funext z
    have hcf := hcont f hf
    have hneg (y : E) : f (-y) = -f y := by
      linarith [hadd y (-y), hzero f hf, show f (y + (-y)) = f 0 by rw [add_neg_cancel]]
    let p : K → ℝ := fun k => w z k *
      (Real.exp (f (ψ z k)) + Real.exp (f (-ψ z k)) - 2)
    have hplus (y : E) : 0 ≤ Real.exp (f y) + Real.exp (f (-y)) - 2 := by
      have he : Real.exp (f y) * Real.exp (f (-y)) = 1 := by rw [← Real.exp_add, hneg, add_neg_cancel,
        Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp (f y) - 1), Real.exp_pos (f y),
        show Real.exp (f y) * (Real.exp (f y) + Real.exp (f (-y)) - 2) =
          (Real.exp (f y) - 1) ^ 2 by nlinarith [he]]
    have h₁ : Integrable (fun k => w z k * Real.exp (f (ψ z k))) ν :=
      integrable_of_continuous ν ((hw z).mul (hcf.comp (hψ z)).rexp)
    have h₂ : Integrable (fun k => w z k * Real.exp (f (-ψ z k))) ν :=
      integrable_of_continuous ν ((hw z).mul (hcf.comp (hψ z).neg).rexp)
    have hp : Continuous p := (hw z).mul
      (((hcf.comp (hψ z)).rexp.add (hcf.comp (hψ z).neg).rexp).sub continuous_const)
    have hright := hreflect z (fun y => Real.exp (f y)) hcf.rexp (fun _ => Real.exp_nonneg _)
    have hm (x : E) : (∫ k, w x k * Real.exp (f (ψ x k)) ∂ν) = 1 := by
      simpa only [zero_add, hzero f hf, Real.exp_zero] using hmean f hf 0 x
    have hi : ∫ k, p k ∂ν = 0 := by
      simp only [p, mul_sub, mul_add, mul_comm (w z _) (2 : ℝ)]
      have h₁₂ : Integrable (fun k => w z k * Real.exp (f (ψ z k)) +
          w z k * Real.exp (f (-ψ z k))) ν := h₁.add h₂
      rw [integral_sub h₁₂ ((integrable_of_continuous ν (hw z)).const_mul 2),
        integral_add h₁ h₂, integral_const_mul, hmass, hright, hm, hm]
      norm_num
    have hp₀ : p = 0 := Measure.eq_of_ae_eq
      ((integral_eq_zero_iff_of_nonneg (fun k => mul_nonneg (hpos z k).le (hplus (ψ z k)))
        (integrable_of_continuous ν hp)).mp hi) hp continuous_const
    obtain ⟨k, hk⟩ := hcover z
    have hsum : Real.exp (f z) + Real.exp (f (-z)) - 2 = 0 := by
      have he := congrFun hp₀ k
      change w z k * (Real.exp (f (ψ z k)) + Real.exp (f (-ψ z k)) - 2) = 0 at he
      rw [hk] at he
      exact (mul_eq_zero.mp he).resolve_left (hpos z k).ne'
    have hprod : Real.exp (f z) * Real.exp (f (-z)) = 1 := by
      rw [← Real.exp_add, hneg, add_neg_cancel, Real.exp_zero]
    have hsq : (Real.exp (f z) - 1) ^ 2 = 0 := by
      calc
        _ = Real.exp (f z) * (Real.exp (f z) + Real.exp (f (-z)) - 2) := by
          rw [mul_sub, mul_add, hprod]
          ring
        _ = 0 := by rw [hsum, mul_zero]
    change f z = 0
    apply Real.exp_injective
    rw [Real.exp_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hupper (f : E → ℝ) (hf : f ∈ L) (z : E) : f z ≤ 0 := by
    obtain ⟨M, hM, hmax⟩ := maximizers L ⟨hL, ⟨f, hf⟩, Subset.rfl, hshift⟩ z
    obtain ⟨T, hT, hmin⟩ := minimize _ hmax
    obtain ⟨f₀, hf₀⟩ := hmin.1.2.1
    have heq (g : E → ℝ) (hg : g ∈ T) : g = f₀ := by
      funext y
      obtain ⟨N, -, hN⟩ := maximizers T hmin.1 y
      have he : {v ∈ T | v y = N} = T := hmin.eq_of_le hN (fun _ hv => hv.1)
      exact ((show g ∈ {v ∈ T | v y = N} by rwa [he]).2).trans
        ((show f₀ ∈ {v ∈ T | v y = N} by rwa [he]).2).symm
    have hadd (x y : E) : f₀ (x + y) = f₀ x + f₀ y := by
      have ht := congrFun (heq _ (hmin.1.2.2.2 f₀ hf₀ x)) y
      change f₀ (x + y) - f₀ x = f₀ y at ht
      linarith
    have hz := congrFun (character_zero f₀ (hmin.1.2.2.1 hf₀) hadd) z
    exact (hM f hf).trans_eq ((hT hf₀).2.symm.trans hz)
  intro f hf
  funext x
  have hlo := hupper _ (hshift f hf x) (-x)
  simp only [translate, add_neg_cancel, hzero f hf, zero_sub, neg_nonpos] at hlo
  exact (hupper f hf x).antisymm hlo

/-- A function with a translation modulus and asymptotically vanishing log-mean errors has
locally uniformly vanishing normalized translates for reflected compact averages. -/
def SymmetricCompactAverageLimitStatement : Prop :=
  ∀ [CompactSpace K] [BorelSpace K] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (ψ : E → K → E) (w : E → K → ℝ),
    (∀ z, Continuous (ψ z)) → (∀ z, Continuous (w z)) →
    (∀ z k, 0 < w z k) → (∀ z, ∫ k, w z k ∂ν = 1) →
    (∀ z, ∃ k, ψ z k = z) →
    (∀ z (F : E → ℝ), Continuous F → (∀ x, 0 ≤ F x) →
      (∫ k, w z k * F (-ψ z k) ∂ν) = ∫ k, w (-z) k * F (ψ (-z) k) ∂ν) →
    ∀ (l : Filter E) (v q : E → ℝ),
      (∀ x y, |v (x + y) - v x| ≤ q y) → Tendsto q (𝓝 0) (𝓝 0) →
      (∀ x z, Tendsto (fun X => logIntegralExp ν (w z)
        (fun k => v (X + x + ψ z k) - v (X + x))) l (𝓝 0)) →
      ∀ s, IsCompact s → TendstoUniformlyOn (fun X y => v (X + y) - v X) 0 l s

omit [CompactSpace K] [BorelSpace K] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
theorem symmetricCompactAverageLimit : SymmetricCompactAverageLimitStatement (E := E) ν := by
  classical
  intro instCompact instBorel instFinite instOpenPos ψ w hψ hw hpos hmass hcover
    hreflect l v q hmod hq herror s hs
  have : Nonempty K := ⟨(hcover 0).choose⟩
  let B : Set (E → ℝ) := {f | f 0 = 0 ∧ ∀ x y, |f (x + y) - f x| ≤ q y}
  have hBzero : (0 : E → ℝ) ∈ B := by
    refine ⟨rfl, fun x y => ?_⟩
    simpa using (abs_nonneg (v (x + y) - v x)).trans (hmod x y)
  have hBclosed : IsClosed B := by
    have heq : B = {f | f 0 = 0} ∩ ⋂ x : E, ⋂ y : E, {f | |f (x + y) - f x| ≤ q y} := by
      ext f
      simp [B]
    rw [heq]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (((continuous_apply (x + y)).sub (continuous_apply x)).abs) continuous_const)
  have hbox : IsCompact (Set.pi univ (fun y : E => Icc (-q y) (q y))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hB : IsCompact B := hbox.of_isClosed_subset hBclosed fun f hf y _ => by
    have hh := hf.2 0 y
    rw [zero_add, hf.1, sub_zero] at hh
    exact abs_le.mp hh
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hshiftB (f : E → ℝ) (hf : f ∈ B) (x : E) : translate f x ∈ B := by
    refine ⟨by simp [translate], fun a b => ?_⟩
    simpa only [translate, ← add_assoc, sub_sub_sub_cancel_right] using hf.2 (x + a) b
  have hequi : Equicontinuous ((↑) : B → E → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hq' : Tendsto (fun y => q (y - x)) (𝓝 x) (𝓝 0) := by
      have ht : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 (x - x)) :=
        (continuous_id.sub continuous_const).continuousAt
      rw [sub_self] at ht
      exact hq.comp ht
    filter_upwards [hq' (gt_mem_nhds hε)] with y hy f
    rw [dist_comm, Real.dist_eq]
    have h := f.property.2 x (y - x)
    rw [show x + (y - x) = y by abel] at h
    exact h.trans_lt hy
  let C : Set (Set E) := {t | IsCompact t}
  have hUC : Continuous (UniformOnFun.ofFun C ∘ ((↑) : B → E → ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro f
    have hcoverC : ⋃₀ C = univ := eq_univ_of_forall fun x =>
      mem_sUnion_of_mem (mem_singleton x) (show {x} ∈ C from isCompact_singleton)
    exact (EquicontinuousOn.tendsto_uniformOnFun_iff_pi
      (𝔖 := C) (fun _ h => h) hcoverC (fun t _ => hequi.equicontinuousOn t)
      (𝓝 f) f.val).mpr continuous_subtype_val.continuousAt
  let error (f : E → ℝ) (x z : E) := logIntegralExp ν (w z)
    (fun k => f (x + ψ z k) - f x)
  have herror_cont (x z : E) : Continuous (fun f : B => error f.val x z) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let t : Set E := insert x (range (fun k => x + ψ z k))
    have htc : IsCompact t := isCompact_range ((hψ z).const_add x) |>.insert x
    have ht : Tendsto (UniformOnFun.ofFun C ∘ ((↑) : B → E → ℝ)) (𝓝 f)
        (𝓝 (UniformOnFun.ofFun C f.val)) := hUC.continuousAt
    have hu : TendstoUniformlyOn ((↑) : B → E → ℝ) f.val (𝓝 f) t :=
      UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp ht t htc
    have hu' := (Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity).mp hu
      (ε / 3) (by positivity)
    filter_upwards [hu'] with g hg
    have hdiff (y : E) (hy : y ∈ t) : |g.val y - f.val y| ≤ ε / 3 := by
      have h := hg y hy
      change dist (f.val y) (g.val y) < ε / 3 at h
      rw [dist_comm, Real.dist_eq] at h
      exact h.le
    rw [Real.dist_eq]
    apply (abs_logIntegralExp_sub_le ν (hw z) (hpos z)
      (((hequi.continuous g).comp ((hψ z).const_add x)).sub continuous_const)
      (((hequi.continuous f).comp ((hψ z).const_add x)).sub continuous_const) _).trans_lt
      (show ε / 3 + ε / 3 < ε from by linarith)
    intro k
    change |(g.val (x + ψ z k) - g.val x) - (f.val (x + ψ z k) - f.val x)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hdiff _ (mem_insert_of_mem _ (mem_range_self k)))
      (hdiff _ (mem_insert _ _)))
  let L : Set (E → ℝ) := {f | f ∈ B ∧ ∀ x z, error f x z = 0}
  have hL : IsCompact L := by
    let T : Set B := ⋂ x : E, ⋂ z : E, {f | error f.val x z = 0}
    have hTc : IsClosed T := isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_eq (herror_cont x z) continuous_const
    have himage : Subtype.val '' T = L := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g.property, by simpa only [T, mem_iInter, mem_ofPred_eq] using hg⟩
      · intro hf
        exact ⟨⟨f, hf.1⟩, by simpa only [T, mem_iInter, mem_ofPred_eq] using hf.2, rfl⟩
    rw [← himage]
    exact hTc.isCompact.image continuous_subtype_val
  have hshiftL (f : E → ℝ) (hf : f ∈ L) (x : E) : translate f x ∈ L := by
    refine ⟨hshiftB f hf.1 x, fun a z => ?_⟩
    simpa only [error, translate, ← add_assoc, sub_sub_sub_cancel_right] using hf.2 (x + a) z
  have hmean (f : E → ℝ) (hf : f ∈ L) (x z : E) :
      (∫ k, w z k * Real.exp (f (x + ψ z k)) ∂ν) = Real.exp (f x) := by
    have hc : Continuous (fun k => f (x + ψ z k) - f x) :=
      ((hequi.continuous ⟨f, hf.1⟩).comp ((hψ z).const_add x)).sub continuous_const
    have he := congrArg Real.exp (hf.2 x z)
    change Real.exp (Real.log (∫ k, w z k * Real.exp (f (x + ψ z k) - f x) ∂ν)) =
      Real.exp 0 at he
    rw [Real.exp_log (weightedIntegralExp_pos ν (hw z) (hpos z) hc),
      Real.exp_zero] at he
    simp only [Real.exp_sub, ← mul_div_assoc, integral_div, div_eq_one_iff_eq (Real.exp_ne_zero _)]
      at he
    exact he
  have hrigid := compact_limit_rigidity ν ψ w hψ hw hpos hmass hcover hreflect L hL
    (fun f hf => hequi.continuous ⟨f, hf.1⟩) (fun _ hf => hf.1.1) hshiftL hmean
  let F (X : E) : B := ⟨translate v X, by
    refine ⟨by simp [translate], fun a b => ?_⟩
    simpa only [translate, ← add_assoc, sub_sub_sub_cancel_right] using hmod (X + a) b⟩
  have hFt : Tendsto F l (𝓝 (⟨0, hBzero⟩ : B)) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro f hf
    apply Subtype.ext
    apply hrigid f.val
    refine ⟨f.property, fun x z => ?_⟩
    have hcl := hf.continuousAt_comp (herror_cont x z).continuousAt
    have ht : Tendsto ((fun f : B => error f.val x z) ∘ F) l (𝓝 0) := by
      change Tendsto (fun X => logIntegralExp ν (w z)
        (fun k => (v (X + (x + ψ z k)) - v X) - (v (X + x) - v X))) l (𝓝 0)
      simpa only [← add_assoc, sub_sub_sub_cancel_right]
        using herror x z
    exact tendsto_nhds_unique' hcl (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans ht))
  have ht : Tendsto (UniformOnFun.ofFun C ∘ ((↑) : B → E → ℝ) ∘ F) l
      (𝓝 (UniformOnFun.ofFun C (0 : E → ℝ))) := hUC.continuousAt.tendsto.comp hFt
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp ht s hs

end Langlands.Analysis
