import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {I W : Type} {p q : I → ℝ → ℂ}

theorem SeriesIntegrable.add (hp : SeriesIntegrable volume p) (hq : SeriesIntegrable volume q) :
    SeriesIntegrable volume fun i t => p i t + q i t := by
  simpa only [neg_one_mul, sub_neg_eq_add] using hp.sub (hq.const_mul (-1))

theorem lineSum_add (hp : SeriesIntegrable volume p) (hq : SeriesIntegrable volume q) :
    lineSum (fun i t => p i t + q i t) = lineSum p + lineSum q := by
  refine HasSum.unique (hp.add hq).hasSum ?_
  exact (hp.hasSum.add hq.hasSum).congr_fun fun i => integral_add (hp.2 i) (hq.2 i)

namespace WeylDifference

def phase (R t : ℝ) := Complex.exp (↑(2 * R * t) * Complex.I)

theorem phase_add (R s t : ℝ) : phase (R+s) t = phase R t * phase s t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_cancel (R t : ℝ) : phase R t * phase (-R) t = 1 := by
  rw [← phase_add, add_neg_cancel]
  simp [phase]

theorem norm_phase (R t : ℝ) : ‖phase R t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_series (hp : SeriesIntegrable volume p) (R : ℝ) :
    SeriesIntegrable volume fun i t => phase R t * p i t := by
  exact hp.bdd_mul (b := fun _ t => phase R t) (fun _ => by unfold phase; fun_prop)
    (C := 1) fun _ t => (norm_phase R t).le

/-- The multiplier of the three-term Hecke insertion. -/
def weight (z : Pair) := (trace z ^ 2 * det z ^ (-1 : ℤ) - 4)^2

theorem weight_eq (z : Pair) : weight z =
    trace z ^ 4 * det z ^ (-2 : ℤ) - 8 * (trace z ^ 2 * det z ^ (-1 : ℤ)) + 16 := by
  simp only [weight, zpow_neg, zpow_ofNat, ← inv_pow]
  ring

theorem weight_series {v : I → ℝ → W → Pair} (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (w : W) (hp : SeriesIntegrable volume p) :
    SeriesIntegrable volume (fun i t => weight (v i t w) * p i t) := by
  refine (((hp.word_mul hv [(w,4,-2)]).sub ((hp.word_mul hv [(w,2,-1)]).const_mul 8)).add
    (hp.const_mul 16)).congr (ae_of_all _ fun t i => ?_)
  simp only [weight_eq, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- The coefficients of the two phases may include the Weyl denominators. -/
def diagonal (a b c d : I → ℝ → ℂ) (R : ℝ) (i : I) (t : ℝ) :=
  (R : ℂ) * a i t + b i t + phase R t * c i t - phase (-R) t * d i t

variable {a b c d : I → ℝ → ℂ}

private theorem second (s : ℝ) (h : ∀ᶠ R in atTop, SeriesIntegrable volume (diagonal a b c d R)) :
    ∀ᶠ R in atTop, SeriesIntegrable volume fun i t =>
      phase R t * (phase s t - 1)^2 * c i t - phase (-R) t * (phase (-s) t - 1)^2 * d i t := by
  have hs := tendsto_atTop_add_const_right (atTop : Filter ℝ) s tendsto_id
  filter_upwards [h, hs.eventually h, hs.eventually (hs.eventually h)] with R h₀ h₁ h₂
  refine ((h₂.sub h₁).sub (h₁.sub h₀)).congr (ae_of_all _ fun t i => ?_)
  simp only [id, diagonal, neg_add, phase_add, Complex.ofReal_add]
  ring

private theorem multiply (hp : SeriesIntegrable volume p) (R s r : ℝ) :
    SeriesIntegrable volume fun i t => (phase s t - phase (-s) t) * (1 + phase r t)^2 *
      (phase R t * p i t) := by
  refine (phase_series hp R).bdd_mul (b := fun _ t => (phase s t - phase (-s) t) *
    (1 + phase r t)^2) (fun _ => by unfold phase; fun_prop) (C := 8) (fun i t => ?_)
  rw [norm_mul, norm_pow]
  have hs := norm_sub_le (phase s t) (phase (-s) t)
  have hr := norm_add_le (1 : ℂ) (phase r t)
  simp only [norm_one, norm_phase] at hs hr
  exact (mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity)
    (by positivity)).trans (by norm_num)

private theorem isolate {u v x y A B : ℂ} (hu : u*v = 1) (hx : x*y = 1) :
    let L := x * (u-1)^2 * A - y * (v-1)^2 * B
    let M := x*u * (u-1)^2 * A - y*v * (v-1)^2 * B
    (u-v)*(1+v)^2 * (y * (M - v * L)) = (u-v)^4 * A ∧
    (u-v)*(1+u)^2 * (x * (M - u * L)) = (u-v)^4 * B := by
  intro L M
  have h₁ : M - v * L = (u-v) * (x * (u-1)^2 * A) := by unfold L M; ring
  have h₂ : M - u * L = (u-v) * (y * (v-1)^2 * B) := by unfold L M; ring
  have h₃ : (1+v)*(u-1) = u-v := by linear_combination hu
  have h₄ : (1+u)*(v-1) = -(u-v) := by linear_combination hu
  rw [h₁,h₂]
  constructor
  · convert_to (u-v)^2 * ((1+v)*(u-1))^2 * (x*y) * A = _ using 1
    · ring
    rw [h₃,hx]
    ring
  · convert_to (u-v)^2 * ((1+u)*(v-1))^2 * (x*y) * B = _ using 1
    · ring
    rw [h₄,hx]
    ring

/-- Four large radii give absolute integrability of each weighted oscillatory
coefficient. No continuity in the parameter is needed. -/
theorem crossed (s : ℝ) {v : I → ℝ → W → Pair} (w : W)
    (hs : ∀ i t, c i t ≠ 0 ∨ d i t ≠ 0 →
      trace (v i t w)^2 * det (v i t w)^(-1 : ℤ) - 4 = (phase s t - phase (-s) t)^2)
    (h : ∀ᶠ R in atTop, SeriesIntegrable volume (diagonal a b c d R)) :
    SeriesIntegrable volume (fun i t => weight (v i t w) * c i t) ∧
    SeriesIntegrable volume (fun i t => weight (v i t w) * d i t) := by
  have hS := second s h
  obtain ⟨R,h₀,h₁⟩ := (hS.and ((tendsto_atTop_add_const_right atTop s tendsto_id).eventually hS)).exists
  have hpair (t : ℝ) (i : I) := isolate (A := c i t) (B := d i t) (phase_cancel s t) (phase_cancel R t)
  constructor
  · refine (multiply (h₁.sub (phase_series h₀ (-s))) (-R) s (-s)).congr (ae_of_all _ fun t i => ?_)
    simp only [id, neg_add, phase_add]
    refine (hpair t i).1.trans ?_
    by_cases e : c i t = 0
    · simp [e]
    rw [weight, hs i t (.inl e)]
    ring
  · refine (multiply (h₁.sub (phase_series h₀ s)) R s s).congr (ae_of_all _ fun t i => ?_)
    simp only [id, neg_add, phase_add]
    refine (hpair t i).2.trans ?_
    by_cases e : d i t = 0
    · simp [e]
    rw [weight, hs i t (.inr e)]
    ring

end WeylDifference
end Langlands.KazhdanPatterson.RankTwoMoments
