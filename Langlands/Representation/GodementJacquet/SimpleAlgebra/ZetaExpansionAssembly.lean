import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Langlands.Representation.RankinSelberg.LaurentTransport
import Langlands.Representation.RankinSelberg.SpectralRescaling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Rational continuations of matched zeta expansions -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg

private theorem denom_eval_ne_zero_of_dvd {x : ℂ} {P Q : Polynomial ℂ} (h : P ∣ Q)
    (hQ : Q.eval x ≠ 0) : P.eval x ≠ 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [Polynomial.eval_mul] at hQ
  exact left_ne_zero_of_mul hQ

private theorem denom_eval_add {x : ℂ} {R S : RatFunc ℂ}
    (hR : R.denom.eval x ≠ 0) (hS : S.denom.eval x ≠ 0) :
    (R + S).denom.eval x ≠ 0 :=
  denom_eval_ne_zero_of_dvd (RatFunc.denom_add_dvd R S) (by simpa using mul_ne_zero hR hS)

private theorem denom_eval_const (a x : ℂ) : (RatFunc.C a).denom.eval x ≠ 0 := by simp

private theorem rationalContinuation_const (q : ℕ) (a : ℂ) :
    HasRationalContinuation q (fun _ => a) (RatFunc.C a) :=
  ⟨0, fun s _ => ⟨denom_eval_const _ _, by simp⟩⟩

private theorem rationalContinuation_add {q : ℕ} {R S : RatFunc ℂ} {f g : ℂ → ℂ}
    (hf : HasRationalContinuation q f R) (hg : HasRationalContinuation q g S) :
    HasRationalContinuation q (fun s => f s + g s) (R + S) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, fun s hs => ?_⟩
  obtain ⟨hdR, heR⟩ := ha s ((le_max_left a b).trans_lt hs)
  obtain ⟨hdS, heS⟩ := hb s ((le_max_right a b).trans_lt hs)
  refine ⟨denom_eval_add hdR hdS, ?_⟩
  dsimp only
  rw [heR, heS, RatFunc.eval_add _ _ (by simpa using hdR) (by simpa using hdS)]

private theorem rationalContinuation_sum {q : ℕ} {ι : Type*} (S : Finset ι)
    (Z : ι → ℂ → ℂ) (R : ι → RatFunc ℂ)
    (h : ∀ i ∈ S, HasRationalContinuation q (Z i) (R i)) :
    HasRationalContinuation q (fun s => ∑ i ∈ S, Z i s) (∑ i ∈ S, R i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using rationalContinuation_const q 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact rationalContinuation_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem continuous_spectralPoint {q : ℕ} (hq : 1 < q) :
    Continuous (spectralPoint q) := by
  have : NeZero (q : ℂ) := ⟨by exact_mod_cast (Nat.zero_lt_one.trans hq).ne'⟩
  exact (continuous_const_cpow (q : ℂ)).comp continuous_neg

private theorem continuousAt_ratEval {A : Type*} [TopologicalSpace A] {f : A → ℂ} {a : A}
    (hf : ContinuousAt f a) {R : RatFunc ℂ} (h : R.denom.eval (f a) ≠ 0) :
    ContinuousAt (fun t => R.eval (RingHom.id ℂ) (f t)) a := by
  simp only [RatFunc.eval, Polynomial.eval₂_id]
  exact (R.num.continuous.continuousAt.comp hf).div (R.denom.continuous.continuousAt.comp hf) h

private theorem eventually_denom_ne_zero (R : RatFunc ℂ) {f : ℝ → ℂ}
    (hf : Function.Injective f) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), R.denom.eval (f t) ≠ 0 := by
  classical
  have hfinite : {t : ℝ | R.denom.eval (f t) = 0}.Finite := by
    apply ((R.denom.roots.toFinset.finite_toSet).preimage hf.injOn).subset
    intro t ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero R)).mpr ht)
  exact (Filter.eventually_cofinite.mpr (by simpa only [not_not] using hfinite)).filter_mono
    (nhdsNE_le_cofinite 0)

private theorem gamma_of_eventually {q : ℕ} (hq : 1 < q) {G R D : RatFunc ℂ}
    (h : ∀ s : ℂ, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      D.eval (RingHom.id ℂ) (spectralPoint q (1 - (s + (t : ℂ)))) =
        G.eval (RingHom.id ℂ) (spectralPoint q (s + (t : ℂ))) *
        R.eval (RingHom.id ℂ) (spectralPoint q (s + (t : ℂ)))) :
    GammaFunctionalEquation q 1 0 G R D := by
  intro s hR hD hG
  have hc : Continuous (fun t : ℝ => spectralPoint q (s + (t : ℂ))) :=
    (continuous_spectralPoint hq).comp (continuous_const.add Complex.continuous_ofReal)
  have hd : Continuous (fun t : ℝ => spectralPoint q (1 - (s + (t : ℂ)))) :=
    (continuous_spectralPoint hq).comp (continuous_const.sub
      (continuous_const.add Complex.continuous_ofReal))
  have hrC := continuousAt_ratEval (R := R) (a := 0) hc.continuousAt (by simpa using hR)
  have hdC := continuousAt_ratEval (R := D) (a := 0) hd.continuousAt (by simpa using hD)
  have hgC := continuousAt_ratEval (R := G) (a := 0) hc.continuousAt (by simpa using hG)
  have hEq := tendsto_nhds_unique_of_eventuallyEq
    (hdC.continuousWithinAt.tendsto) ((hgC.mul hrC).continuousWithinAt.tendsto) (h s)
  simpa using hEq

private theorem spectralPoint_translate_injective {q : ℕ} (hq : 1 < q) (s : ℂ) :
    Function.Injective (fun t : ℝ => spectralPoint q (s + t)) := by
  intro t u h
  apply spectralPoint_ofReal_injective hq
  simp only [spectralPoint_add hq] at h
  exact mul_right_cancel₀ (spectralPoint_ne_zero hq s) h

private theorem eventually_denom_spectral {q : ℕ} (hq : 1 < q) (R : RatFunc ℂ) (s : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), R.denom.eval (spectralPoint q (s + (t : ℂ))) ≠ 0 :=
  eventually_denom_ne_zero R (spectralPoint_translate_injective hq s)

private theorem eventually_denom_reflected {q : ℕ} (hq : 1 < q) (R : RatFunc ℂ) (s : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), R.denom.eval (spectralPoint q (1 - (s + (t : ℂ)))) ≠ 0 := by
  have h := eventually_denom_ne_zero R
    ((spectralPoint_translate_injective hq (1 - s)).comp (neg_injective (G := ℝ)))
  simpa only [Function.comp_def, Complex.ofReal_neg, ← sub_eq_add_neg, sub_sub] using h

private theorem gamma_add {q : ℕ} (hq : 1 < q) {G R₁ R₂ D₁ D₂ : RatFunc ℂ}
    (h₁ : GammaFunctionalEquation q 1 0 G R₁ D₁)
    (h₂ : GammaFunctionalEquation q 1 0 G R₂ D₂) :
    GammaFunctionalEquation q 1 0 G (R₁ + R₂) (D₁ + D₂) := by
  apply gamma_of_eventually hq
  intro s
  filter_upwards [eventually_denom_spectral hq G s, eventually_denom_spectral hq R₁ s,
    eventually_denom_spectral hq R₂ s, eventually_denom_reflected hq D₁ s,
    eventually_denom_reflected hq D₂ s] with t hg hr₁ hr₂ hd₁ hd₂
  have h₁' := h₁ (s + t) hr₁ hd₁ hg
  have h₂' := h₂ (s + t) hr₂ hd₂ hg
  simp only [pow_zero, one_mul] at h₁' h₂'
  rw [RatFunc.eval_add _ _ (by simpa using hd₁) (by simpa using hd₂),
    RatFunc.eval_add _ _ (by simpa using hr₁) (by simpa using hr₂), h₁', h₂', mul_add]

private theorem gamma_mul {q : ℕ} (hq : 1 < q) {G₁ G₂ R₁ R₂ D₁ D₂ : RatFunc ℂ}
    (h₁ : GammaFunctionalEquation q 1 0 G₁ R₁ D₁)
    (h₂ : GammaFunctionalEquation q 1 0 G₂ R₂ D₂) :
    GammaFunctionalEquation q 1 0 (G₁ * G₂) (R₁ * R₂) (D₁ * D₂) := by
  apply gamma_of_eventually hq
  intro s
  filter_upwards [eventually_denom_spectral hq G₁ s, eventually_denom_spectral hq G₂ s,
    eventually_denom_spectral hq R₁ s, eventually_denom_spectral hq R₂ s,
    eventually_denom_reflected hq D₁ s, eventually_denom_reflected hq D₂ s]
    with t hg₁ hg₂ hr₁ hr₂ hd₁ hd₂
  have h₁' := h₁ (s + t) hr₁ hd₁ hg₁
  have h₂' := h₂ (s + t) hr₂ hd₂ hg₂
  simp only [pow_zero, one_mul] at h₁' h₂'
  rw [RatFunc.eval_mul _ _ (by simpa using hd₁) (by simpa using hd₂),
    RatFunc.eval_mul _ _ (by simpa using hg₁) (by simpa using hg₂),
    RatFunc.eval_mul _ _ (by simpa using hr₁) (by simpa using hr₂), h₁', h₂', mul_mul_mul_comm]

private theorem gamma_const_mul {q : ℕ} (hq : 1 < q) {G R D : RatFunc ℂ}
    (h : GammaFunctionalEquation q 1 0 G R D) (a : ℂ) :
    GammaFunctionalEquation q 1 0 G (RatFunc.C a * R) (RatFunc.C a * D) := by
  apply gamma_of_eventually hq
  intro s
  filter_upwards [eventually_denom_spectral hq G s, eventually_denom_spectral hq R s,
    eventually_denom_reflected hq D s] with t hg hr hd
  have he := h (s + t) hr hd hg
  simp only [pow_zero, one_mul] at he
  rw [RatFunc.eval_mul _ _ (by simp) (by simpa using hd),
    RatFunc.eval_mul _ _ (by simp) (by simpa using hr), he]
  simp [mul_left_comm]

private theorem gamma_scale {q : ℕ} (hq : 1 < q) {G R D : RatFunc ℂ}
    (h : GammaFunctionalEquation q 1 0 G R D) (a : ℂ) :
    GammaFunctionalEquation q 1 0 (RatFunc.C a * G) R (RatFunc.C a * D) := by
  apply gamma_of_eventually hq
  intro s
  filter_upwards [eventually_denom_spectral hq G s, eventually_denom_spectral hq R s,
    eventually_denom_reflected hq D s] with t hg hr hd
  have he := h (s + t) hr hd hg
  simp only [pow_zero, one_mul] at he
  rw [RatFunc.eval_mul _ _ (by simp) (by simpa using hd),
    RatFunc.eval_mul _ _ (by simp) (by simpa using hg), he]
  simp [mul_assoc]

private theorem gamma_sum {q : ℕ} (hq : 1 < q) {ι : Type*} (S : Finset ι)
    (R D : ι → RatFunc ℂ) {G : RatFunc ℂ}
    (h : ∀ i ∈ S, GammaFunctionalEquation q 1 0 G (R i) (D i)) :
    GammaFunctionalEquation q 1 0 G (∑ i ∈ S, R i) (∑ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [GammaFunctionalEquation]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact gamma_add hq (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Finite matched sums of products of pairs of continuations satisfy the product gamma
relation. One scalar on the dual sum accounts for the relative Fourier normalization. -/
def MatchedZetaContinuationsStatement : Prop :=
  ∀ {q : ℕ}, 1 < q → ∀ {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (c : ℂ) (Z₁ Z₂ Z₁d Z₂d : ι → ℂ → ℂ)
    (R₁ R₂ D₁ D₂ : ι → RatFunc ℂ) (G₁ G₂ : RatFunc ℂ),
    (∀ i, HasRationalContinuation q (Z₁ i) (R₁ i)) →
    (∀ i, HasRationalContinuation q (Z₂ i) (R₂ i)) →
    (∀ i, HasRationalContinuation q (Z₁d i) (D₁ i)) →
    (∀ i, HasRationalContinuation q (Z₂d i) (D₂ i)) →
    (∀ i, GammaFunctionalEquation q 1 0 G₁ (R₁ i) (D₁ i)) →
    (∀ i, GammaFunctionalEquation q 1 0 G₂ (R₂ i) (D₂ i)) →
    let R := ∑ i, RatFunc.C (a i) * (R₁ i * R₂ i)
    let D := RatFunc.C c * ∑ i, RatFunc.C (a i) * (D₁ i * D₂ i)
    HasRationalContinuation q (fun s => ∑ i, a i * (Z₁ i s * Z₂ i s)) R ∧
      HasRationalContinuation q (fun s => c * ∑ i, a i * (Z₁d i s * Z₂d i s)) D ∧
      GammaFunctionalEquation q 1 0 (RatFunc.C c * (G₁ * G₂)) R D

theorem matchedZetaContinuations : MatchedZetaContinuationsStatement := by
  intro q hq ι _ a c Z₁ Z₂ Z₁d Z₂d R₁ R₂ D₁ D₂ G₁ G₂ hR₁ hR₂ hD₁ hD₂ hG₁ hG₂
  refine ⟨rationalContinuation_sum _ _ _ (fun i _ => (rationalContinuation_const q (a i)).mul
      ((hR₁ i).mul (hR₂ i))),
    (rationalContinuation_const q c).mul (rationalContinuation_sum _ _ _
      (fun i _ => (rationalContinuation_const q (a i)).mul ((hD₁ i).mul (hD₂ i)))), ?_⟩
  exact gamma_scale hq (gamma_sum hq _ _ _
    (fun i _ => gamma_const_mul hq (gamma_mul hq (hG₁ i) (hG₂ i)) (a i))) c

end Langlands.GodementJacquet.SimpleAlgebra
