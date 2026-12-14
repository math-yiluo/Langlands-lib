import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergMoments

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory

variable {W I J : Type}

/-- Opposite unitary twists of two independent unitary characters. -/
theorem UnitaryLine.of_twists {v : ℝ → Pair} {a b : ℂ} {ω : ℝ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hω : ω ≠ 0)
    (hv : ∀ s, (v s 0 : ℂ) = a * Complex.exp (↑(ω*s) * Complex.I) ∧
      (v s 1 : ℂ) = b * Complex.exp (-↑(ω*s) * Complex.I)) : UnitaryLine v := by
  have he (x : ℂ) (hx : ‖x‖ = 1) : Complex.exp (x.arg * Complex.I) = x := by
    simpa [hx] using Complex.norm_mul_exp_arg_mul_I x
  refine ⟨Complex.exp (↑((a.arg + b.arg)/2) * Complex.I), ω, (a.arg - b.arg)/2,
    Complex.norm_exp_ofReal_mul_I _, hω, fun s => ?_⟩
  rw [(hv s).1, (hv s).2]
  nth_rw 1 [← he a ha]
  conv => rhs; lhs; lhs; rw [← he b hb]
  simp only [← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  constructor <;> congr 1 <;> ring

/-- A continuous contribution to all mixed words, with a single set of
inducing lines and absolutely summable integrable densities. -/
def LineTrace (t : List (W × ℕ × ℤ) → ℂ) : Prop :=
  ∃ (L : Type) (v : L → ℝ → W → Pair) (d : L → ℝ → ℂ),
    (∀ i w, UnitaryLine fun s => v i s w) ∧ (∀ i, Integrable (d i)) ∧
    (Summable fun i => ∫ s, ‖d i s‖) ∧ ∀ l,
      HasSum (fun i => ∫ s, word l (v i s) * d i s) (t l)

variable {t u : List (W × ℕ × ℤ) → ℂ}

/-- The two trace formulas may have unrelated sets of inducing data. -/
theorem LineTrace.sub (ht : LineTrace t) (hu : LineTrace u) : LineTrace (fun l => t l - u l) := by
  obtain ⟨A, v, d, hv, hd, hs, he⟩ := ht
  obtain ⟨B, w, e, hw, hf, hr, hg⟩ := hu
  refine ⟨A ⊕ B, Sum.elim v w, Sum.elim d (fun i s => -e i s),
    Sum.rec hv hw, Sum.rec hd (fun i => (hf i).neg), Summable.sum _ hs ?_, fun l => ?_⟩
  · change Summable fun i => ∫ s, ‖-e i s‖
    simpa only [norm_neg] using hr
  · simp only [sub_eq_add_neg]
    refine HasSum.sum (he l) ?_
    change HasSum (fun i => ∫ s, word l (w i s) * -e i s) (-u l)
    simp only [mul_neg, integral_neg]
    exact (hg l).neg

/-- Subtract the ordinary auxiliary spectrum and retain the distinguished
term on its own. -/
theorem LineMoments.of_traces {z : I → W → Pair} {x : J → W → Pair} {y : W → Pair}
    {a : I → ℂ} {c : J → ℂ} {b : ℂ} {T U : List (W × ℕ × ℤ) → ℂ}
    (ha : Summable a) (hc : Summable c)
    (hT : ∀ l, HasSum (fun i => word l (z i) * a i) (T l))
    (hU : ∀ l, HasSum (fun j => word l (x j) * c j) (U l - word l y * b))
    (ht : LineTrace t) (hu : LineTrace u) (he : ∀ l, T l + t l = U l + u l) :
    LineMoments (Sum.elim z x) y (Sum.elim a (fun j => -c j)) b := by
  obtain ⟨L, v, d, hv, hd, hs, h⟩ := hu.sub ht
  refine ⟨Summable.sum _ ha hc.neg, L, v, d, hv, hd, hs, fun l => ?_⟩
  have heq : HasSum (fun i => word l (Sum.elim z x i) * Sum.elim a (fun j => -c j) i)
      (T l + -(U l - word l y * b)) := by
    refine HasSum.sum (hT l) ?_
    change HasSum (fun j => word l (x j) * -c j) _
    simp only [mul_neg]
    exact (hU l).neg
  rw [heq.tsum_eq, (h l).tsum_eq]
  linear_combination he l

end Langlands.KazhdanPatterson.RankTwoMoments

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {S : CuspidalOperatorRealization K 1} {t : SpectralSystem (Global.FinitePlace K) 2}
    {V : Finset (Global.FinitePlace K)} {I F G : Type}
    {source : I → Global.FinitePlace K → Pair → Prop}
    {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}

local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- Assemble the comparison using a fixed discrete expansion on each side.
Only the continuous contributions and auxiliary coefficients may depend on
the matching pair after the local character factors have been separated. -/
theorem KPRankTwoSelbergMoments.of_traces
    {z : I → W → Pair} {R : W → ℝ} {a : I → ℂ} {T : G → Words → ℂ}
    (hz : ∀ i w, source i w.val (z i w) ∧ Hermitian (z i w) ∧
      ‖RankTwoMoments.trace (z i w)‖ ≤ R w)
    (hT : ∀ ft, Summable (fun i => a i * p i ft) ∧ ∀ l,
      HasSum (fun i => word l (z i) * (a i * p i ft)) (T ft l))
    {J : Type} {x : J → W → Pair} {y : W → Pair} {B : W → ℝ} {b : ℂ} {U : F → Words → ℂ}
    (hx : ∀ j w, Hermitian (x j w) ∧ ‖RankTwoMoments.trace (x j w)‖ ≤ B w)
    (hy : ∀ w : W, ∀ ht : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val ht)
    (haux : ∀ j, ∃ (m : ℕ) (d : Fin m → PositiveRankCuspidalClass K),
      Finset.univ.val.map d ≠ IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
      KPIsobaricBlockProduct (V := V) d (fun w => Eigenvalues.ofTuple (x j w)))
    (hb : b ≠ 0)
    (hU : ∀ f, ∃ c : J → ℂ, Summable c ∧ ∀ l,
      Summable (fun j => word l (x j) * c j) ∧
      U f l = word l y * (b * q f) + ∑' j, word l (x j) * c j)
    (he : ∀ f ft, P f ft → ∃ t₁ t₂ : Words → ℂ, LineTrace t₁ ∧ LineTrace t₂ ∧
      ∀ l, T ft l + t₁ l = U f l + t₂ l) :
    KPRankTwoSelbergMoments S t V source P p q := by
  refine ⟨J, Sum.elim z x, y, fun w => max (R w) (B w), ?_, hy,
    fun i w => (hz i w).1, haux, b, a, hb, fun f ft h => ?_⟩
  · rintro (i|j) w
    · exact ⟨(hz i w).2.1, (hz i w).2.2.trans (le_max_left _ _)⟩
    · exact ⟨(hx j w).1, (hx j w).2.trans (le_max_right _ _)⟩
  · obtain ⟨c, hc, hsum⟩ := hU f
    obtain ⟨t₁, t₂, ht₁, ht₂, heq⟩ := he f ft h
    refine ⟨fun j => -c j, LineMoments.of_traces (hT ft).1 hc (hT ft).2 ?_ ht₁ ht₂ heq⟩
    intro l
    rw [(hsum l).2, add_sub_cancel_left]
    exact (hsum l).1.hasSum

end Langlands.KazhdanPatterson
