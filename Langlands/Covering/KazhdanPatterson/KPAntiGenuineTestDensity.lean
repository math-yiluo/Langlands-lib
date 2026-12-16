import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Testing anti-genuine distributions by scalar multiplication -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology
open scoped CompactlySupported ComplexConjugate Classical

variable {E G A : Type*} [Group E] [TopologicalSpace E] [TopologicalSpace G] [CommGroup A]
  [Finite A] {κ : A →* E} {ε : FaithfulCoefficientCharacter A} {p : E → G}

namespace kpTraceAntiGenuine

private theorem norm_char (ε : FaithfulCoefficientCharacter A) (a : A) :
    ‖((ε.val a)⁻¹ : ℂˣ).val‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := Nat.card A) _ (Nat.card_pos.ne')
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, pow_card_eq_one', map_one, inv_one, Units.val_one]

omit [Finite A] in
private theorem descend (hp : IsQuotientMap p) (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y)
    (u : E → ℂ) (hu : Continuous u) (hi : ∀ a x, u (κ a * x) = u x) :
    ∃ g : C(G, ℂ), ∀ x, g (p x) = u x := by
  let g := u ∘ Function.surjInv hp.surjective
  have hg : g ∘ p = u := by
    funext x
    obtain ⟨a, ha⟩ := hκ _ x (Function.surjInv_eq hp.surjective (p x))
    exact (congrArg u ha).trans (hi a x)
  exact ⟨⟨g, hp.continuous_iff.mpr (hg.symm ▸ hu : Continuous (g ∘ p))⟩, congrFun hg⟩

/-- Decompose a compact test into finitely many products of prescribed tests
and continuous functions of the projection. -/
theorem decompose (hp : IsQuotientMap p) (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y)
    {T : Set C_c(E, ℂ)} (ht : ∀ f ∈ T, kpTraceAntiGenuine κ ε f)
    (hn : ∀ x, ∃ f ∈ T, f x ≠ 0) {h : C_c(E, ℂ)} (hh : kpTraceAntiGenuine κ ε h) :
    ∃ (s : Finset T) (g : T → C(G, ℂ)),
      h = ∑ i ∈ s, (g i).comp (⟨p, hp.continuous⟩ : C(E, G)) • i.val := by
  let U (i : T) := {x | i.val x ≠ 0}
  have hU (i : T) : IsOpen (U i) := isOpen_ne_fun i.val.continuous continuous_const
  obtain ⟨s, hs⟩ := h.hasCompactSupport.elim_finite_subcover U hU (by
    intro x _
    obtain ⟨f, hf, hx⟩ := hn x
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hx⟩)
  let w (x : E) := ∑ i ∈ s, ‖i.val x‖ ^ 2
  have cw : Continuous w := continuous_finsetSum _ fun i _ => i.val.continuous.norm.pow 2
  have hw (x) (hx : x ∈ tsupport h) : 0 < w x := by
    obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, pow_pos (norm_pos_iff.mpr hix) _⟩
  obtain ⟨δ, hδ, hmin⟩ := h.hasCompactSupport.exists_forall_le' cw.continuousOn hw
  let d (x : E) := (max (w x) δ : ℝ)
  have cd : Continuous d := cw.max continuous_const
  have hd (x) : (d x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le (le_max_right _ _)).ne'
  have hi (a : A) (x : E) : d (κ a * x) = d x := by
    simp only [d, w, ht _ (Subtype.property _) a x, norm_mul, norm_char, one_mul]
  have hg (i : T) : ∃ g : C(G, ℂ), ∀ x, g (p x) = h x * conj (i.val x) / d x := by
    apply descend hp hκ
    · exact (h.continuous.mul (continuous_star.comp i.val.continuous)).div (Complex.continuous_ofReal.comp cd) hd
    · intro a x
      rw [hi, hh, ht _ i.property, map_mul, mul_mul_mul_comm, Complex.mul_conj', norm_char]
      simp
  choose g hg using hg
  refine ⟨s, g, ?_⟩
  ext x
  rw [CompactlySupportedContinuousMap.sum_apply]
  change h x = ∑ i ∈ s, g i (p x) * i.val x
  have he (i : T) : g i (p x) * i.val x = (h x / d x) * (‖i.val x‖ ^ 2 : ℝ) := by
    rw [hg, div_mul_eq_mul_div, mul_assoc, Complex.conj_mul', Complex.ofReal_pow, div_mul_eq_mul_div]
  simp_rw [he]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  by_cases hx : h x = 0
  · simp [hx]
  change h x = h x / d x * (w x : ℂ)
  have hdx : d x = w x := max_eq_left (hmin x (subset_tsupport h hx))
  exact (by rw [← hdx, div_mul_cancel₀ _ (hd x)])

/-- Sequential closure under pointwise limits dominated in modulus by one compact test. -/
def ClosedUnderDominatedLimits (N : Submodule ℂ C_c(E, ℂ)) : Prop :=
  ∀ (u : ℕ → C_c(E, ℂ)) (v b : C_c(E, ℂ)), (∀ n, u n ∈ N) →
    (∀ n x, ‖u n x‖ ≤ ‖b x‖) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) → v ∈ N

/-- A subspace closed under pointwise convergence dominated by a compact test
contains all anti-genuine tests if it contains a nonvanishing family multiplied
by the pullbacks of a separating real algebra. -/
theorem mem_of_multipliers (hp : IsQuotientMap p) (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y)
    {T : Set C_c(E, ℂ)} (ht : ∀ f ∈ T, kpTraceAntiGenuine κ ε f)
    (hn : ∀ x, ∃ f ∈ T, f x ≠ 0) (N : Submodule ℂ C_c(E, ℂ))
    (hlim : ClosedUnderDominatedLimits N)
    {R : Subalgebra ℝ C(G, ℝ)} (hR : R.SeparatesPoints)
    (hm : ∀ f ∈ T, ∀ g ∈ R, g.comp (⟨p, hp.continuous⟩ : C(E, G)) • f ∈ N)
    {h : C_c(E, ℂ)} (hh : kpTraceAntiGenuine κ ε h) : h ∈ N := by
  let π : C(E, G) := ⟨p, hp.continuous⟩
  obtain ⟨s, g, hg⟩ := hh.decompose hp hκ ht hn
  rw [hg]
  refine N.sum_mem fun i _ => ?_
  let f := i.val
  have hr (w : C(G, ℝ)) : w.comp π • f ∈ N := by
    have hc : IsCompact (p '' tsupport f) := f.hasCompactSupport.image hp.continuous
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn w.continuous.continuousOn
    obtain ⟨δ, -, hδ, hd⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 by norm_num)
    choose v hv hv' using fun n =>
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hR w hc (hδ n).1
    refine hlim (fun n => (v n).comp π • f) _ ((M + 1) • f) (fun n => hm f i.property _ (hv n)) ?_ ?_
    · intro n x
      change ‖v n (p x) • f x‖ ≤ ‖(M + 1) • f x‖
      by_cases hx : f x = 0
      · simp [hx]
      have hpx : p x ∈ p '' tsupport f := ⟨x, subset_tsupport f hx, rfl⟩
      rw [norm_smul, norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ‖v n (p x) - w (p x)‖ + ‖w (p x)‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + M := add_le_add ((hv' n _ hpx).trans (hδ n).2).le (hM _ hpx)
        _ ≤ ‖M + 1‖ := by rw [add_comm, Real.norm_eq_abs]; exact le_abs_self _
    · intro x
      change Tendsto (fun n => v n (p x) • f x) atTop (𝓝 (w (p x) • f x))
      by_cases hx : f x = 0
      · simp [hx]
      refine Tendsto.smul ?_ tendsto_const_nhds
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hd (fun _ => norm_nonneg _) fun n =>
          (hv' n _ ⟨x, subset_tsupport f hx, rfl⟩).le)
  let u : C(G, ℝ) := ⟨_, Complex.continuous_re.comp (g i).continuous⟩
  let v : C(G, ℝ) := ⟨_, Complex.continuous_im.comp (g i).continuous⟩
  have he : (g i).comp π • f = u.comp π • f + Complex.I • (v.comp π • f) := by
    ext x
    change g i (p x) * f x = (g i (p x)).re • f x + Complex.I * ((g i (p x)).im • f x)
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm Complex.I,
      ← add_mul, Complex.re_add_im]
  exact he.symm ▸ N.add_mem (hr u) (N.smul_mem Complex.I (hr v))

end kpTraceAntiGenuine
end Langlands.KazhdanPatterson
