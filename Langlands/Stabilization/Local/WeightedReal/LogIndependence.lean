import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! # Substitution in squarefree identities between shifted logarithms -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

private lemma right_le_punctured (p : ℝ) : 𝓝[>] p ≤ 𝓝[≠] p :=
  nhdsWithin_mono _ fun _ ht => ne_of_gt ht

private lemma not_log_quotient {p : ℝ} {q : ℝ → ℂ} (hq : MeromorphicAt q p)
    (he : ∀ᶠ t in 𝓝[>] p, q t = (Real.log (t - p) : ℂ)) : False := by
  have hsub : Tendsto (fun t => t - p) (𝓝[>] p) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>] p ≤ 𝓝 p from nhdsWithin_le_nhds)).sub_const p
  have hsub' : Tendsto (fun t => t - p) (𝓝[>] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsub, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show p < t from ht)
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub'
  have hdiv : Tendsto (fun t => ‖q t‖) (𝓝[>] p) atTop := by
    apply (tendsto_abs_atBot_atTop.comp hlog).congr'
    filter_upwards [he] with t ht
    simp [ht, Function.comp_def]
  have hneg : meromorphicOrderAt q p < 0 := by
    by_contra! h
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hq h
    exact not_tendsto_atTop_of_tendsto_nhds (hc.norm.mono_left (right_le_punctured p)) hdiv
  have hzero : Tendsto ((fun t => t - p) • q) (𝓝[>] p) (𝓝 0) := by
    have hlim : Tendsto (fun t => ((t - p) * Real.log (t - p) : ℝ)) (𝓝[>] p) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hsub
    apply (show Tendsto (fun t => (((t - p) * Real.log (t - p) : ℝ) : ℂ)) (𝓝[>] p)
      (𝓝 0) from by simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp hlim).congr'
    filter_upwards [he] with t ht
    simp [ht, Complex.real_smul]
  have ha : MeromorphicAt (fun t => t - p) p :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hle : meromorphicOrderAt ((fun t => t - p) • q) p ≤ 0 := by
    rw [meromorphicOrderAt_smul ha hq, meromorphicOrderAt_id_sub_const]
    cases hn : meromorphicOrderAt q p with
    | top => simp [hn] at hneg
    | coe n =>
      rw [hn] at hneg
      norm_cast at hneg ⊢
      omega
  rcases hle.eq_or_lt with h | h
  · obtain ⟨c, hc, hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero (ha.smul hq) h
    exact hc (tendsto_nhds_unique (hl.mono_left (right_le_punctured p)) hzero)
  · have hl := tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg h)
    exact not_tendsto_atTop_of_tendsto_nhds hzero.norm (hl.mono_left (right_le_punctured p))

/-- A logarithmic term cannot cancel an analytic function at its singularity. -/
lemma split_log {p : ℝ} {f g : ℝ → ℂ} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (h : ∀ᶠ t in 𝓝[>] p, f t * (Real.log (t - p) : ℂ) = g t) :
    (∀ᶠ t in 𝓝 p, f t = 0) ∧ (∀ᶠ t in 𝓝 p, g t = 0) := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · refine ⟨h0, hg.frequently_zero_iff_eventually_zero.mp ?_⟩
    refine Filter.Frequently.filter_mono (Eventually.frequently ?_) (right_le_punctured p)
    filter_upwards [h, h0.filter_mono nhdsWithin_le_nhds] with t ht ht0
    rw [← ht, ht0, zero_mul]
  · exfalso
    apply not_log_quotient (hg.meromorphicAt.div hf.meromorphicAt)
    filter_upwards [h, hne.filter_mono (right_le_punctured p)] with t ht htne
    exact (div_eq_iff htne).mpr (ht.symm.trans (mul_comm _ _))

open Function

/-- An expression in finitely many real coordinates, of degree at most one
separately in each coordinate. -/
structure SquarefreeExpression (S : Finset ℝ) (F : (ℝ → ℝ) → ℂ) : Prop where
  depends : ∀ x y : ℝ → ℝ, (∀ p ∈ S, x p = y p) → F x = F y
  expand : ∀ p ∈ S, ∀ x : ℝ → ℝ,
    F x = (F (update x p 1) - F (update x p 0)) * (x p : ℂ) + F (update x p 0)

namespace SquarefreeExpression

variable {S : Finset ℝ} {F : (ℝ → ℝ) → ℂ}

lemma const (c : ℂ) : SquarefreeExpression S (fun _ => c) :=
  ⟨fun _ _ _ => rfl, by intros; simp⟩

lemma add {G : (ℝ → ℝ) → ℂ} (hf : SquarefreeExpression S F) (hg : SquarefreeExpression S G) :
    SquarefreeExpression S (fun x => F x + G x) := by
  constructor
  · exact fun x y hxy => congrArg₂ (· + ·) (hf.depends x y hxy) (hg.depends x y hxy)
  · intro p hp x
    rw [hf.expand p hp x, hg.expand p hp x]
    ring

lemma scale (c : ℂ) (hf : SquarefreeExpression S F) :
    SquarefreeExpression S (fun x => c * F x) := by
  constructor
  · exact fun x y hxy => congrArg (c * ·) (hf.depends x y hxy)
  · intro p hp x
    rw [hf.expand p hp x]
    ring

/-- The form taken by an independent product on a line with distinct zeros. -/
lemma shiftedProduct {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i, p i ∈ S) (hi : Injective p) :
    SquarefreeExpression S (fun x => ∏ i, ((a i + x (p i) : ℝ) : ℂ)) := by
  classical
  constructor
  · intro x y h
    exact Finset.prod_congr rfl fun i _ => by rw [h _ (hp i)]
  · intro q _ x
    by_cases h : ∃ j, p j = q
    · obtain ⟨j, rfl⟩ := h
      have he (v : ℝ) : (∏ i, ((a i + update x (p j) v (p i) : ℝ) : ℂ)) =
          ((a j + v : ℝ) : ℂ) * ∏ i ∈ Finset.univ.erase j, ((a i + x (p i) : ℝ) : ℂ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hmem => by
          rw [update_of_ne (hi.ne (Finset.mem_erase.mp hmem).1)]
      rw [he 0, he 1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      push_cast
      ring
    · have he (v : ℝ) : (∏ i, ((a i + update x q v (p i) : ℝ) : ℂ)) =
          ∏ i, ((a i + x (p i) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun i _ => by rw [update_of_ne (show p i ≠ q from fun e => h ⟨i, e⟩)]
      rw [he 1, he 0]
      simp

lemma freeze {p : ℝ} (h : SquarefreeExpression (insert p S) F) (hp : p ∉ S) (v : ℝ) :
    SquarefreeExpression S (fun x => F (update x p v)) := by
  constructor
  · refine fun x y hxy => h.depends _ _ ?_
    intro q hq
    by_cases he : q = p
    · simp [he]
    · simp [he, hxy q ((Finset.mem_insert.mp hq).resolve_left he)]
  · intro q hq x
    have he : q ≠ p := ne_of_mem_of_not_mem hq hp
    simpa only [update_comm he.symm, update_of_ne he] using
      h.expand q (Finset.mem_insert_of_mem hq) (update x p v)

/-- The simultaneous substitution of logarithms on the line. -/
def logs (t p : ℝ) := Real.log (t - p)

lemma analytic (h : SquarefreeExpression S F) {t : ℝ} (ht : ∀ p ∈ S, p < t) :
    AnalyticAt ℝ (fun u => F (logs u)) t := by
  induction S using Finset.induction_on_max generalizing F with
  | empty =>
    have he : (fun u => F (logs u)) = fun _ : ℝ => F 0 :=
      funext fun _ => h.depends _ _ (by simp)
    rw [he]
    exact analyticAt_const
  | insert p S hlt ih =>
    have hp : p ∉ S := fun hp => lt_irrefl p (hlt p hp)
    have hs : ∀ q ∈ S, q < t := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    have hl : AnalyticAt ℝ (fun u => (logs u p : ℂ)) t := by
      have hsub : AnalyticAt ℝ (fun u => u - p) t := analyticAt_id.sub analyticAt_const
      exact Complex.ofRealCLM.analyticAt _ |>.comp
        (hsub.log (sub_pos.mpr (ht p (Finset.mem_insert_self _ _))))
    have h0 := ih (h.freeze hp 0) hs
    have h1 := ih (h.freeze hp 1) hs
    exact (((h1.sub h0).mul hl).add h0).congr
      (Eventually.of_forall fun u => (h.expand p (Finset.mem_insert_self _ _) (logs u)).symm)

/-- A squarefree expression vanishing on a germ of the logarithmic curve to
the right of every singularity vanishes after every substitution. -/
theorem vanish (h : SquarefreeExpression S F) {t : ℝ} (ht : ∀ p ∈ S, p < t)
    (hz : ∀ᶠ u in 𝓝 t, F (logs u) = 0) (x : ℝ → ℝ) : F x = 0 := by
  induction S using Finset.induction_on_max generalizing F t with
  | empty => exact (h.depends x (logs t) (by simp)).trans hz.self_of_nhds
  | insert p S hlt ih =>
    have hp : p ∉ S := fun hp => lt_irrefl p (hlt p hp)
    have ha : AnalyticOnNhd ℝ (fun u => F (logs u)) (Ioi p) := by
      intro u hu
      apply h.analytic
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hu
      · exact lt_trans (hlt q hq) hu
    have hid := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
      (show t ∈ Ioi p from ht p (Finset.mem_insert_self _ _)) hz
    have a := h.freeze hp 0
    have b := h.freeze hp 1
    have h0 := a.analytic hlt
    obtain ⟨hd, hn⟩ := split_log ((b.analytic hlt).sub h0) h0.neg (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have he : F (logs u) = 0 := hid hu
      rw [h.expand p (Finset.mem_insert_self _ _)] at he
      exact eq_neg_of_add_eq_zero_left he)
    have ha0 : ∀ᶠ u in 𝓝 p, F (update (logs u) p 0) = 0 := by
      simpa using hn
    have hb0 : ∀ᶠ u in 𝓝 p, F (update (logs u) p 1) = 0 := by
      filter_upwards [ha0, hd] with u hu hd'
      exact (sub_eq_zero.mp hd').trans hu
    have hx0 : F (update x p 0) = 0 := ih a hlt ha0
    have hx1 : F (update x p 1) = 0 := ih b hlt hb0
    rw [h.expand p (Finset.mem_insert_self _ _), hx0, hx1]
    simp

theorem vanish_atTop (h : SquarefreeExpression S F)
    (hz : ∀ᶠ u in atTop, F (logs u) = 0) (x : ℝ → ℝ) : F x = 0 := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hz
  obtain ⟨a, ha⟩ := S.finite_toSet.bddAbove
  obtain ⟨t, ht⟩ := exists_gt (max a b)
  apply h.vanish (t := t) (fun p hp => (ha hp).trans_lt ((le_max_left _ _).trans_lt ht)) _ x
  filter_upwards [lt_mem_nhds ((le_max_right _ _).trans_lt ht)] with u hu using hb _ hu.le

end SquarefreeExpression

end Langlands.Stabilization.Local.WeightedReal.Separation
