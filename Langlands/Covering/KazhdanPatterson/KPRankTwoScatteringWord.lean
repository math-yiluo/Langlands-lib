import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSection
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.LocalFactor.Euler.Definitions
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory Langlands.Unramified Langlands.Correspondence Langlands.Global CompletionPadic

variable {K : Type} [Field K] [NumberField K] (V : Finset (FinitePlace K))

local notation "A" => AdelicGL K 2
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- Ordered outside convolution on scalar sections. -/
def sectionWord : Words → (A → ℂ) → A → ℂ
  | [], φ => φ
  | (w, m, k) :: l, φ => fun x =>
    ∫ g, ordinaryTest (p := residuePrime w.val) (padicField w.val) m k g *
      sectionWord l φ (x * sectionPlace w.val g) ∂sphericalHaar (padicField w.val) 1

theorem sectionWord_eq {φ : A → ℂ} {z : W → Pair}
    (hφ : ∀ w : W, IsOrdinarySectionAt w.val (z w) φ) (l : Words) :
    sectionWord V l φ = word l z • φ := by
  induction l with
  | nil => exact (one_smul ℂ φ).symm
  | cons a l ih =>
    obtain ⟨w, m, k⟩ := a
    funext x
    rw [sectionWord, ih]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (word l z) (φ _)]
    rw [integral_const_mul, (hφ w).integral, eval_ordinaryTest]
    change _ = (trace (z w) ^ m * det (z w) ^ k * word l z) * φ x
    ring

/-- A finite matrix trace with an arbitrary weight on the left. Columns
are test images, with their coordinates read out after outside convolution. -/
def scatteringWord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (L : Fin n → (A → ℂ) →ₗ[ℂ] ℂ) (B : Fin n → A → ℂ) (l : Words) : ℂ :=
  Matrix.trace (M * Matrix.of (fun j k => L j (sectionWord V l (B k))))

theorem scatteringWord_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (L : Fin n → (A → ℂ) →ₗ[ℂ] ℂ) (B : Fin n → A → ℂ) {z : W → Pair}
    (hB : ∀ k (w : W), IsOrdinarySectionAt w.val (z w) (B k)) (l : Words) :
    scatteringWord V M L B l = word l z * scatteringWord V M L B [] := by
  have he : Matrix.of (fun j k => L j (sectionWord V l (B k))) =
      word l z • Matrix.of (fun j k => L j (sectionWord V [] (B k))) := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, sectionWord_eq V (hB k) l, map_smul,
      sectionWord]
  rw [scatteringWord, he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rfl

private theorem q_gt (v : FinitePlace K) :
    1 < ((padicField v).canonicalTopologicalData.residueCardinality : ℝ) := by
  exact_mod_cast (padicField v).canonicalTopologicalData.residueCardinality_gt_one

/-- The uniformizer values after twisting by the opposite norm powers
with exponents `is` and `-is`. -/
def inducingTwist (v : FinitePlace K) (z : Pair) (s : ℝ) : Pair :=
  let q : ℝ := (padicField v).canonicalTopologicalData.residueCardinality
  have hq : 0 < q := zero_lt_one.trans (q_gt v)
  ![z 0 * LocalFactor.spectralParameter q hq (s * Complex.I),
    z 1 * LocalFactor.spectralParameter q hq (-(s * Complex.I))]

theorem unitaryLine_inducingTwist (v : FinitePlace K) {z : Pair}
    (hz : ∀ j, ‖(z j : ℂ)‖ = 1) : UnitaryLine (inducingTwist v z) := by
  refine UnitaryLine.of_twists (hz 0) (hz 1) (neg_ne_zero.mpr (Real.log_pos (q_gt v)).ne') ?_
  intro s
  simp only [inducingTwist, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul,
    LocalFactor.spectralParameter, Units.val_mk0, Complex.ofReal_mul, Complex.ofReal_neg]
  constructor <;> congr 2 <;> ring

/-- A trace power costs at most two per factor. Determinant powers cost one. -/
theorem word_bound_two {Y : Type} (z : Y → Pair)
    (hz : ∀ w, ‖trace (z w)‖ ≤ 2 ∧ ‖det (z w)‖ = 1) (l : List (Y × ℕ × ℤ)) :
    ‖word l z‖ ≤ (2 : ℝ) ^ (l.map fun a => a.2.1).sum := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    obtain ⟨w, m, k⟩ := a
    change ‖trace (z w) ^ m * det (z w) ^ k * word l z‖ ≤ _
    rw [norm_mul, norm_mul, norm_zpow, (hz w).2, one_zpow, mul_one, norm_pow,
      List.map_cons, List.sum_cons, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz w).1 m) ih (norm_nonneg _) (by positivity)

variable {I : Type} {n : I → ℕ}
  (M : ∀ i, ℝ → Matrix (Fin (n i)) (Fin (n i)) ℂ)
  (L : ∀ i, ℝ → Fin (n i) → (AdelicGL K 2 → ℂ) →ₗ[ℂ] ℂ)
  (B : ∀ i, ℝ → Fin (n i) → AdelicGL K 2 → ℂ)

/-- Extract the full line trace from the weighted matrix integrals using
only absolute integrability of the empty-word traces across the lines. -/
theorem lineTrace_of_scatteringWord {z : I → W → Pair}
    (hz : ∀ i w j, ‖(z i w j : ℂ)‖ = 1)
    (hB : ∀ i s k (w : W), IsOrdinarySectionAt w.val (inducingTwist w.val (z i w) s) (B i s k))
    (hd : ∀ i, Integrable fun s => scatteringWord V (M i s) (L i s) (B i s) [])
    (hs : Summable fun i => ∫ s, ‖scatteringWord V (M i s) (L i s) (B i s) []‖) :
    LineTrace (fun l => ∑' i, ∫ s, scatteringWord V (M i s) (L i s) (B i s) l) := by
  let d (i : I) (s : ℝ) := scatteringWord V (M i s) (L i s) (B i s) []
  let v (i : I) (s : ℝ) (w : W) := inducingTwist w.val (z i w) s
  have hv (i : I) (w : W) : UnitaryLine fun s => v i s w :=
    unitaryLine_inducingTwist w.val (hz i w)
  refine ⟨I, v, d, hv, hd, hs, fun l => ?_⟩
  have he (i : I) (s : ℝ) : scatteringWord V (M i s) (L i s) (B i s) l =
      word l (v i s) * d i s := scatteringWord_eq V _ _ _ (z := v i s) (hB i s) l
  simp_rw [he]
  apply Summable.hasSum
  let C := (2 : ℝ) ^ (l.map fun a => a.2.1).sum
  refine (hs.mul_left C).of_norm_bounded fun i => ?_
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hd i).norm.const_mul C)
  refine ae_of_all _ fun s => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact word_bound_two (v i s) (fun w => ⟨((hv i w).bounds s).2, ((hv i w).bounds s).1.1⟩) l

/-- Extract a common integrable density from a scattering expression for
all words. Only the empty-word matrix trace needs a decay estimate. -/
theorem lineTrace_of_scatteringWord_decay {z : I → W → Pair}
    (hz : ∀ i w j, ‖(z i w j : ℂ)‖ = 1)
    (hB : ∀ i s k (w : W), IsOrdinarySectionAt w.val (inducingTwist w.val (z i w) s) (B i s k))
    (hm : ∀ i, AEStronglyMeasurable (fun s => scatteringWord V (M i s) (L i s) (B i s) []) volume)
    {c : I → ℝ} (hc : Summable c)
    (hb : ∀ i, ∀ᵐ s ∂volume, ‖scatteringWord V (M i s) (L i s) (B i s) []‖ ≤
      c i * (1 + ‖s‖) ^ (-(2 : ℝ)))
    : LineTrace (fun l => ∑' i, ∫ s, scatteringWord V (M i s) (L i s) (B i s) l) := by
  let d (i : I) (s : ℝ) := scatteringWord V (M i s) (L i s) (B i s) []
  let g (s : ℝ) := (1 + ‖s‖) ^ (-(2 : ℝ))
  have hg : Integrable g := integrable_one_add_norm (by simp)
  have hd (i : I) : Integrable (d i) := ((hg.const_mul (c i))).mono' (hm i) (hb i)
  refine lineTrace_of_scatteringWord V M L B hz hB hd ?_
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (hc.mul_right (∫ s, g s))
    intro i
    rw [← integral_const_mul]
    exact integral_mono_ae (hd i).norm (hg.const_mul _) (hb i)

end Langlands.KazhdanPatterson.RankTwoMoments
