import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic
import Langlands.Covering.KazhdanPatterson.KPJointCoverTrace

/-! # Haar normalization of the mixed-word comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open Global Automorphic Unramified RankTwoMoments _root_.MeasureTheory KPTraceCoverData
variable {K : Type} [Field K] [NumberField K]

namespace RankTwoMoments
variable (V : Finset (FinitePlace K)) {F G : Type}
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- The two discrete traces differ by a spectral correction after a single
nonzero rescaling of the genuine trace, independent of both tests and word. -/
def HasNormalizedComparison (P : F → G → Prop) (T : G → Words → ℂ) (U : F → Words → ℂ) : Prop :=
  ∃ r : ℂ, r ≠ 0 ∧ ∀ f g, P f g → SpectralCorrection V (fun l => r * T g l - U f l)

variable {V} {P : F → G → Prop}

/-- The geometric expression is ordinary minus the covering degree times
covering. The ratio of the two normalizations is constant in the word. -/
theorem HasNormalizedComparison.of_periods
    {T : G → Words → ℂ} {U : F → Words → ℂ} {n : ℕ} [NeZero n]
    {d z : ℂ} (hd : d ≠ 0) (hz : z ≠ 0)
    (h : ∀ f g, P f g → ∃ A B : ℝ → Words → ℂ,
      SpectralAsymptotic V (U f) (fun R l => (jointMomentScale V l * d) * A R l) ∧
      SpectralAsymptotic V (T g) (fun R l => (jointMomentScale V l * z) * B R l) ∧
      SpectralAsymptotic V 0 (fun R l => jointMomentScale V l * (A R l - n * B R l))) :
    HasNormalizedComparison V P T U := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨n * d / z,div_ne_zero (mul_ne_zero hn hd) hz,fun f g hp => ?_⟩
  obtain ⟨A,B,ha,hb,he⟩ := h f g hp
  apply (hb.scale (n * d / z)).compare ha
  have he' := he.scale (-d)
  simp only [Pi.zero_apply, mul_zero] at he'
  have heq : (fun R l => n * d / z * (jointMomentScale V l * z * B R l) -
      jointMomentScale V l * d * A R l) =
      fun R l => -d * (jointMomentScale V l * (A R l - n * B R l)) := by
    funext R l
    field_simp
    ring
  rw [heq]
  exact he'

end RankTwoMoments

variable [CompactSpace (AdeleQuotient K)]
    {S : CuspidalOperatorRealization K 1} {t : SpectralSystem (FinitePlace K) 2}
    {V : Finset (FinitePlace K)} {I F G : Type}
    {source : I → FinitePlace K → Pair → Prop}
    {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- Absorb the common scalar in the genuine spectral coefficients. The ordinary
detecting coefficient and the outside parameter families stay unchanged. -/
theorem KPRankTwoSelbergMoments.of_normalized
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
    (he : HasNormalizedComparison V P T U) :
    KPRankTwoSelbergMoments S t V source P p q := by
  obtain ⟨r,_,hr⟩ := he
  refine KPRankTwoSelbergMoments.of_correction (a := fun i => r * a i)
    (T := fun g l => r * T g l) hz ?_ hx hy haux hb hU hr
  intro ft
  obtain ⟨hs,hw⟩ := hT ft
  refine ⟨by simpa only [mul_assoc] using hs.mul_left r, fun l => ?_⟩
  apply ((hw l).mul_left r).congr_fun
  intro i
  ring

end Langlands.KazhdanPatterson
