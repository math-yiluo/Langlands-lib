import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelContinuous
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace

/-! # Fixed character pairs and unitary lines in the rank-two trace formula -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open Global Automorphic Unramified RankTwoMoments _root_.MeasureTheory
variable {K : Type} [Field K] [NumberField K]
namespace RankTwoMoments

variable (V : Finset (FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- A common index for the fixed terms of all tests. -/
abbrev FixedHeckePair := {z : W → Pair // IsHeckePair V z ∧ ∀ w, Hermitian (z w) ∧ ‖trace (z w)‖ ≤ 2}

/-- A contribution supported on unitary lines and summable fixed character pairs. -/
def SpectralCorrection (T : Words → ℂ) : Prop :=
  ∃ (c : FixedHeckePair V → ℂ) (t : Words → ℂ), LineTrace t ∧ ∀ l,
    HasSum (fun j => word l j.val * c j) (T l - t l)

variable {V}

theorem LineTrace.zero {A : Type} : LineTrace (0 : List (A × ℕ × ℤ) → ℂ) := by
  refine ⟨Empty, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim,
    (hasSum_fintype _).summable, fun l => ?_⟩
  convert hasSum_fintype (β := Empty) _ using 1
  simp

theorem LineTrace.correction {t : Words → ℂ} (h : LineTrace t) : SpectralCorrection V t := by
  refine ⟨0,t,h,fun l => ?_⟩
  simp

theorem SpectralCorrection.sub {T U : Words → ℂ} (h : SpectralCorrection V T)
    (g : SpectralCorrection V U) : SpectralCorrection V (fun l => T l - U l) := by
  obtain ⟨c,t,ht,hc⟩ := h
  obtain ⟨d,u,hu,hd⟩ := g
  refine ⟨c-d,_,ht.sub hu,fun l => ?_⟩
  rw [sub_sub_sub_comm]
  simpa only [Pi.sub_apply, mul_sub] using (hc l).sub (hd l)

theorem SpectralCorrection.add {T U : Words → ℂ} (h : SpectralCorrection V T)
    (g : SpectralCorrection V U) : SpectralCorrection V (fun l => T l + U l) := by
  simpa only [Pi.zero_apply, zero_sub, sub_neg_eq_add] using
    h.sub ((LineTrace.zero (A := W)).correction.sub g)

omit [NumberField K] in
private theorem fixed_summable {I : Type} {z : I → W → Pair}
    (hz : ∀ i w, Hermitian (z i w) ∧ ‖trace (z i w)‖ ≤ 2)
    {c : I → ℂ} (hc : Summable c) (l : Words) : Summable fun i => word l (z i) * c i := by
  induction l with
  | nil => simpa only [word, List.map_nil, List.prod_nil, one_mul] using hc
  | cons a l ih =>
    obtain ⟨w,m,k⟩ := a
    apply Summable.of_norm_bounded (ih.norm.mul_left ((2 : ℝ) ^ m))
    intro i
    change ‖trace (z i w) ^ m * det (z i w) ^ k * word l (z i) * c i‖ ≤ _
    rw [mul_assoc, norm_mul, norm_mul, norm_zpow, (hz i w).1.1, one_zpow, mul_one, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz i w).2 m) (norm_nonneg _)

private theorem sum_by_value {I A : Type} (q : I → A) (w : A → ℂ) (c : I → ℂ)
    (hc : Summable (fun i => w (q i) * c i)) :
    HasSum (fun x => w x * ∑' i : q ⁻¹' {x}, c i.val) (∑' i, w (q i) * c i) := by
  apply (hc.hasSum.tsum_fiberwise q).congr_fun
  intro x
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  have he : q i.val = x := i.property
  exact congrArg (fun y => w y * c i.val) he.symm

/-- Collect repeated fixed terms by their outside systems. -/
theorem SpectralCorrection.fixed {I : Type} {z : I → W → Pair}
    (hz : ∀ i w, Hermitian (z i w) ∧ ‖trace (z i w)‖ ≤ 2) (hp : ∀ i, IsHeckePair V (z i))
    {c : I → ℂ} (hc : Summable c) :
    SpectralCorrection V (fun l => ∑' i, word l (z i) * c i) := by
  let q : I → FixedHeckePair V := fun i => ⟨z i, hp i, hz i⟩
  refine ⟨fun x => ∑' i : q ⁻¹' {x}, c i.val, 0, LineTrace.zero, fun l => ?_⟩
  rw [Pi.zero_apply, sub_zero]
  exact sum_by_value q (fun x => word l x.val) c (fixed_summable hz hc l)

end RankTwoMoments

variable [CompactSpace (AdeleQuotient K)]
    {S : CuspidalOperatorRealization K 1} {t : SpectralSystem (FinitePlace K) 2}
    {V : Finset (FinitePlace K)} {I F G : Type}
    {source : I → FinitePlace K → Pair → Prop}
    {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- The fixed Hecke pairs need no equality of coefficients on the two sides.
They contribute two rank-one blocks to the auxiliary terms. -/
theorem KPRankTwoSelbergMoments.of_correction
    {z : I → W → Pair} {R : W → ℝ} {a : I → ℂ} {T : G → Words → ℂ}
    (hz : ∀ i w, source i w.val (z i w) ∧ Hermitian (z i w) ∧
      ‖RankTwoMoments.trace (z i w)‖ ≤ R w)
    (hT : ∀ ft, Summable (fun i => a i * p i ft) ∧ ∀ l,
      HasSum (fun i => word l (z i) * (a i * p i ft)) (T ft l))
    {J : Type} {x : J → W → Pair} {y : W → Pair} {B : W → ℝ} {b : ℂ} {U : F → Words → ℂ}
    (hx : ∀ j w, Hermitian (x j w) ∧ ‖RankTwoMoments.trace (x j w)‖ ≤ B w)
    (hy : ∀ w : W, ∀ ht : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val ht)
    (haux : ∀ j, OtherBlocks (V := V) S (x j)) (hb : b ≠ 0)
    (hU : ∀ f, ∃ c : J → ℂ, Summable c ∧ ∀ l,
      Summable (fun j => word l (x j) * c j) ∧
      U f l = word l y * (b * q f) + ∑' j, word l (x j) * c j)
    (he : ∀ f ft, P f ft → SpectralCorrection V (fun l => T ft l - U f l)) :
    KPRankTwoSelbergMoments S t V source P p q := by
  let u : J ⊕ FixedHeckePair V → W → Pair := Sum.elim x (fun j => j.val)
  refine ⟨_, Sum.elim z u, y, fun w => max (R w) (max (B w) 2), ?_, hy,
    fun i w => (hz i w).1, ?_, b, a, hb, fun f ft h => ?_⟩
  · rintro (i|j|k) w
    · exact ⟨(hz i w).2.1, (hz i w).2.2.trans (le_max_left _ _)⟩
    · exact ⟨(hx j w).1, (hx j w).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · exact ⟨(k.property.2 w).1, (k.property.2 w).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rintro (j|k)
    · exact haux j
    · exact k.property.1.blocks S
  · obtain ⟨c,hc,hx'⟩ := hU f
    obtain ⟨d,t',ht',hd⟩ := he f ft h
    have hds : Summable d := by simpa only [word, List.map_nil, List.prod_nil, one_mul] using (hd []).summable
    let e : J ⊕ FixedHeckePair V → ℂ := Sum.elim c d
    have hes : Summable e := Summable.sum _ hc hds
    refine ⟨fun j => -e j, LineMoments.of_traces (U := fun l => T ft l - t' l)
      (hT ft).1 hes (hT ft).2 ?_ LineTrace.zero ht' (fun l => by simp)⟩
    intro l
    have hs : HasSum (fun i => word l (u i) * e i)
        ((∑' j, word l (x j) * c j) + (T ft l - U f l - t' l)) :=
      HasSum.sum (hx' l).1.hasSum (hd l)
    convert hs using 1
    rw [(hx' l).2]
    ring

end Langlands.KazhdanPatterson
