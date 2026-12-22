import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularProduct
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement

/-! # Pointwise approximation of the unit in comparisons of fibre traces -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution
open scoped Classical

variable {X : Type}

/-- At each label, pairs of multipliers satisfying the trace identity approximate
one in the pointwise topology. For nonnegative integral weights we require the
terms of the approximating series to have nonnegative real parts. -/
def KPFibreTraceApproximation (δ : X → ℝ) (t : ℝ) (w : X → ℂ) (a : ℂ) : Prop :=
  ∀ s : ℝ, ((1 : X → ℂ), (1 : ℂ)) ∈ closure {z : (X → ℂ) × ℂ |
    ((∀ x, ∃ n : ℕ, w x = n) → ∀ x, δ x = s → 0 ≤ (w x * z.1 x).re) ∧
    HasSum (fun x => (if δ x = s then w x else 0) * z.1 x)
      ((if t = s then a else 0) * z.2)}

namespace KPFibreTraceApproximation

variable {δ : X → ℝ} {t : ℝ} {w : X → ℂ} {a : ℂ}

/-- A partial sum estimate survives pointwise approximation for integral weights. -/
theorem sum_le (h : KPFibreTraceApproximation δ t w a) (hw : ∀ x, ∃ n : ℕ, w x = n)
    (s : ℝ) (E : Finset X) :
    ∑ x ∈ E, (if δ x = s then w x else 0).re ≤ (if t = s then a else 0).re := by
  let P := {z : (X → ℂ) × ℂ |
    ∑ x ∈ E, ((if δ x = s then w x else 0) * z.1 x).re ≤ ((if t = s then a else 0) * z.2).re}
  have hc : IsClosed P := isClosed_le (by fun_prop) (by fun_prop)
  have hm : ((1 : X → ℂ), (1 : ℂ)) ∈ P := by
    refine closure_minimal ?_ hc (h s)
    rintro z ⟨hp,hz⟩
    apply sum_le_hasSum E _ (hz.mapL Complex.reCLM)
    intro x _
    change 0 ≤ ((if δ x = s then w x else 0) * z.1 x).re
    split_ifs with hx
    · exact hp hw x hx
    · simp
  simpa only [P, Set.mem_ofPred_eq, Pi.one_apply, mul_one] using hm

/-- Integral weights vanish off the linear label and have finite support there. -/
theorem integral_support (h : KPFibreTraceApproximation δ t w a) (hw : ∀ x, ∃ n : ℕ, w x = n) :
    (∀ x, w x ≠ 0 → δ x = t) ∧ (Function.support w).Finite := by
  have hpos (x : X) (hx : w x ≠ 0) : 1 ≤ (w x).re := by
    obtain ⟨n, hn⟩ := hw x
    have hn' : n ≠ 0 := by intro h0; apply hx; rw [hn,h0,Nat.cast_zero]
    rw [hn, Complex.natCast_re]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
  have hlabel (x : X) (hx : w x ≠ 0) : δ x = t := by
    by_contra he
    have hb := h.sum_le hw (δ x) {x}
    simp only [Finset.sum_singleton, ite_true, ite_eq_right (Ne.symm he), Complex.zero_re] at hb
    exact (not_le.mpr ((zero_lt_one.trans_le (hpos x hx)))) hb
  refine ⟨hlabel,?_⟩
  by_contra hinf
  obtain ⟨N,hN⟩ := exists_nat_gt a.re
  obtain ⟨E,hE,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  apply hN.not_ge
  calc
    (N : ℝ) = ∑ _x ∈ E, (1 : ℝ) := by simp [hcard]
    _ ≤ ∑ x ∈ E, (if δ x = t then w x else 0).re := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' : w x ≠ 0 := hE hx
      rw [ite_eq_left (hlabel x hx')]
      exact hpos x hx'
    _ ≤ a.re := by simpa using h.sum_le hw t E

/-- Once a dominating integral test has bounded the support, only finitely
many coordinates need to be approximated in the original identity. -/
theorem hasSum_of_dominated (h : KPFibreTraceApproximation δ t w a)
    {v : X → ℂ} {b : ℂ} (hv : KPFibreTraceApproximation δ t v b)
    (hi : ∀ x, ∃ n : ℕ, v x = n) (hs : ∀ x, w x ≠ 0 → v x ≠ 0) :
    (Function.support w).Finite ∧ HasSum w a := by
  obtain ⟨ht,hf⟩ := hv.integral_support hi
  have hw : (Function.support w).Finite := hf.subset (fun x => hs x)
  let E := hw.toFinset
  have hE (x : X) (hx : x ∉ E) : w x = 0 := by
    by_contra hne
    exact hx (hw.mem_toFinset.mpr hne)
  have he (x : X) : (if δ x = t then w x else 0) = w x := by
    split_ifs with hx
    · rfl
    · exact (not_ne_iff.mp fun hn => hx (ht x (hs x hn))).symm
  let P := {z : (X → ℂ) × ℂ | ∑ x ∈ E, w x * z.1 x = a * z.2}
  have hc : IsClosed P := isClosed_eq (by fun_prop) (by fun_prop)
  have hm : ((1 : X → ℂ),(1 : ℂ)) ∈ P := by
    refine closure_minimal ?_ hc (h t)
    rintro z ⟨-,hz⟩
    simp only [he, ite_true] at hz
    exact (hasSum_sum_of_ne_finset_zero (f := fun x => w x * z.1 x) (s := E)
      (fun x hx => by rw [hE x hx,zero_mul])).unique hz
  have ha : ∑ x ∈ E, w x = a := by simpa only [P, Set.mem_ofPred_eq, Pi.one_apply, mul_one] using hm
  exact ⟨hw, ha ▸ hasSum_sum_of_ne_finset_zero hE⟩

variable {V : Type} [Fintype V] {G A : V → Type} [∀ v, Group (G v)] [∀ v, Group (A v)]
  [∀ v, Finite (A v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (j : ∀ v, A v →* G v) (ε : ∀ v, A v →* ℂˣ)
  (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
  {U : X → V → Type} [∀ x v, AddCommGroup (U x v)] [∀ x v, Module ℂ (U x v)]
  (π : ∀ x v, Representation ℂ (G v) (U x v)) (hπ : ∀ x v, IsAdmissible (π x v))
  (hg : ∀ x v a u, π x v (j v a) u = (ε v a : ℂ) • u)

include hg in
/-- A product of small compact open units, projected to the anti-genuine
part, detects every nonzero character product for the initial finite test. -/
theorem integral_product (f : ∀ v, SchwartzBruhat (G v)) :
    ∃ g : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (j v) (ε v) (g v)) ∧
      (∀ x, ∃ n : ℕ, (∏ v, Character.distribution (μ v) (π x v) (hπ x v) (g v)) = n) ∧
      ∀ x, (∏ v, Character.distribution (μ v) (π x v) (hπ x v) (f v)) ≠ 0 →
        (∏ v, Character.distribution (μ v) (π x v) (hπ x v) (g v)) ≠ 0 := by
  let _ : ∀ v, Fintype (A v) := fun _ => Fintype.ofFinite _
  choose g m he hne using fun v => exists_kpIntegralTraceTest (μ v) (fun x => π x v)
    (fun x => hπ x v) (f v)
  let p := fun v => antiGenuineProjection (j v) (ε v) (g v)
  have hp (x : X) : (∏ v, Character.distribution (μ v) (π x v) (hπ x v) (p v)) =
      ((∏ v, m v x : ℕ) : ℂ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact (distribution_antiGenuineProjection (μ v) (π x v) (hπ x v) (j v) (ε v) (hg x v)
      (g v)).trans (he v x)
  refine ⟨p, fun v => isAntiGenuine_antiGenuineProjection (j v) (ε v) (g v),
    fun x => ⟨_,hp x⟩, fun x hx => ?_⟩
  rw [hp, Nat.cast_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun v hv => hne v x (Finset.prod_ne_zero_iff.mp hx v hv)

include hg in
/-- It suffices to have approximating identities at each label and each
anti-genuine test. Both finite support and the exact sum then follow. -/
theorem product_hasSum (b : (∀ v, SchwartzBruhat (G v)) → ℂ)
    (h : ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (j v) (ε v) (f v)) →
      KPFibreTraceApproximation δ t
        (fun x => ∏ v, Character.distribution (μ v) (π x v) (hπ x v) (f v)) (b f))
    (f : ∀ v, SchwartzBruhat (G v)) (hf : ∀ v, IsAntiGenuine (j v) (ε v) (f v)) :
    let w := fun x => ∏ v, Character.distribution (μ v) (π x v) (hπ x v) (f v)
    (Function.support w).Finite ∧ HasSum w (b f) := by
  obtain ⟨g,hg',hi,hs⟩ := integral_product j ε μ π hπ hg f
  exact (h f hf).hasSum_of_dominated (h g hg') hi hs

end KPFibreTraceApproximation

end Langlands.KazhdanPatterson
