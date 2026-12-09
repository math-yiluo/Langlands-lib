import Langlands.Covering.GenuineBlockAverageCalculus
import Langlands.Covering.GenuineCutArchimedeanRepresentatives
import Langlands.Covering.GenuineCutAverageDifferences
import Langlands.Covering.GenuineAutomorphicForms

/-! # Translation differences for block constant terms

To pass a translation difference through a cut average, it is enough to have rational
periodicity along that cut. The successive averages defining a block constant term preserve
rational Borel invariance. A compact set of left multipliers then suffices to control the
differences of the constant term by the differences of the original function.
-/

noncomputable section

set_option autoImplicit false

universe u v

open MeasureTheory Set Topology Langlands.Automorphic Langlands.GeneralLinear Langlands.Global
open scoped Pointwise

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E]
  [TopologicalSpace E] [ContinuousMul E] [CompactSpace (AdeleQuotient K)]

section Cut

variable {a b : ℕ} {u : AdelicBlockUnipotent K a b →* E} {φ : E → ℂ}

omit [CompactSpace (AdeleQuotient K)] in
private theorem continuous_integrand_of_periodic (hu : Continuous u) (hφ : Continuous φ)
    (hrat : IsRationallyPeriodic u φ) (e : E) :
    Continuous (constantTermIntegrand u φ e) := by
  rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff,
    show constantTermIntegrand u φ e ∘ matrixQuotientMap =
      fun X => φ (u (Multiplicative.ofAdd X) * e) from
      funext (constantTermIntegrand_matrixQuotientMap hrat e)]
  exact hφ.comp ((hu.comp continuous_ofAdd).mul continuous_const)

/-- A mean-zero cut average bounds the value of a rationally periodic function by its
translation differences on representatives of the cut quotient. -/
theorem norm_le_of_blockUnipotentAverage_eq_zero_of_periodic_differences
    (hu : Continuous u) (hφ : Continuous φ) (hrat : IsRationallyPeriodic u φ)
    (e : E) (hzero : blockUnipotentAverage u φ e = 0)
    {C : Set (Matrix (Fin a) (Fin b) (Adeles K))}
    (hC : ∀ q : Matrix (Fin a) (Fin b) (AdeleQuotient K), ∃ X ∈ C, matrixQuotientMap X = q)
    (n : ℕ) {B : ℝ} (hB : ∀ X ∈ C, ‖iteratedTranslationDifference n
      (fun j => φ (u (Multiplicative.ofAdd (j • X)) * e))‖ ≤ B) :
    ‖φ e‖ ≤ B := by
  let Q := Matrix (Fin a) (Fin b) (AdeleQuotient K)
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := matrixQuotientHaar K a b
  have : μ.IsAddHaarMeasure := matrixQuotientHaar_isAddHaarMeasure K a b
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (matrixQuotientHaar K a b))
  let f : Q → ℂ := constantTermIntegrand u φ e
  have hf : Continuous f := continuous_integrand_of_periodic hu hφ hrat e
  have hmk (X : Matrix (Fin a) (Fin b) (Adeles K)) :
      f (cutQuotientAddHom X) = φ (u (Multiplicative.ofAdd X) * e) :=
    constantTermIntegrand_matrixQuotientMap hrat e X
  have heq : (∫ q, iteratedTranslationDifference n (fun j => f (j • q)) ∂μ) = φ e := by
    rw [integral_iteratedTranslationDifference_nsmul μ hf hzero
      (fun _ hj => cutQuotient_nsmul_surjective hj)]
    simpa using hmk 0
  rw [← heq]
  have hbound (q : Q) : ‖iteratedTranslationDifference n (fun j => f (j • q))‖ ≤ B := by
    obtain ⟨X, hX, hXq⟩ := hC q
    have hXq' : cutQuotientAddHom X = q := hXq
    rw [← hXq']
    simpa only [← map_nsmul, hmk] using hB X hX
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hbound)

/-- A uniform difference bound on cut translates is preserved by the cut average under
rational periodicity. -/
theorem norm_iteratedTranslationDifference_blockUnipotentAverage_le_of_periodic
    (hu : Continuous u) (hφ : Continuous φ) (hrat : IsRationallyPeriodic u φ)
    (e : ℕ → E) {C : Set (Matrix (Fin a) (Fin b) (Adeles K))}
    (hC : ∀ q : Matrix (Fin a) (Fin b) (AdeleQuotient K), ∃ X ∈ C, matrixQuotientMap X = q)
    (n : ℕ) {B : ℝ} (hB : ∀ X ∈ C, ‖iteratedTranslationDifference n
      (fun j => φ (u (Multiplicative.ofAdd X) * e j))‖ ≤ B) :
    ‖iteratedTranslationDifference n (fun j => blockUnipotentAverage u φ (e j))‖ ≤ B := by
  let Q := Matrix (Fin a) (Fin b) (AdeleQuotient K)
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := matrixQuotientHaar K a b
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (matrixQuotientHaar K a b))
  let f (j : ℕ) := constantTermIntegrand u φ (e j)
  have hI (j : ℕ) : Integrable (f j) μ :=
    (continuous_integrand_of_periodic hu hφ hrat (e j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ‖iteratedTranslationDifference n (fun j => ∫ q, f j q ∂μ)‖ ≤ B
  rw [← integral_iteratedTranslationDifference hI]
  have hbound (q : Q) : ‖iteratedTranslationDifference n (fun j => f j q)‖ ≤ B := by
    obtain ⟨X, hX, rfl⟩ := hC q
    have hmk (j : ℕ) : f j (matrixQuotientMap X) = φ (u (Multiplicative.ofAdd X) * e j) :=
      constantTermIntegrand_matrixQuotientMap hrat (e j) X
    simpa only [hmk] using hB X hX
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hbound)

end Cut

variable {r : ℕ} {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

omit [ContinuousMul E] in
/-- A right invariance neighborhood for the original function also works for its cut average. -/
theorem HasFiniteLevel.blockUnipotentAverage {a b : ℕ} {φ : E → ℂ}
    (hφ : HasFiniteLevel p φ) (u : AdelicBlockUnipotent K a b →* E) :
    HasFiniteLevel p (blockUnipotentAverage u φ) := by
  filter_upwards [hφ] with y hy
  intro hyInf e
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by
    simp only [constantTermIntegrand, ← mul_assoc, hy hyInf]

variable (U : UnipotentLiftFamily p s)

omit [ContinuousMul E] in
/-- Finite level is preserved by successive cut averages. -/
theorem HasFiniteLevel.stepFold {φ : E → ℂ} (hφ : HasFiniteLevel p φ)
    (S : Fin r → Prop) [DecidablePred S] (L : List (Fin r)) :
    HasFiniteLevel p (stepFold U S L φ) := by
  induction L generalizing φ with
  | nil => exact hφ
  | cons k L ih =>
    rw [stepFold_cons]
    split_ifs
    · exact ih (hφ.blockUnipotentAverage _)
    · exact ih hφ

omit [ContinuousMul E] in
/-- A block constant term inherits finite level from the original function. -/
theorem HasFiniteLevel.blockConstantTerm (P : BlockShape r) {φ : E → ℂ}
    (hφ : HasFiniteLevel p φ) : HasFiniteLevel p (blockConstantTerm U P φ) := by
  rw [blockConstantTerm_eq_stepFold]
  exact hφ.stepFold U _ _

variable (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
  (hker : ∀ x, p x = 1 → x ^ m = 1)

include hcent hm hker in
/-- Successive cut averages preserve difference bounds from a compact set of left translates.
The set depends only on the chosen cuts and their lifts. -/
theorem exists_compact_stepFold_difference_bound (S : Fin r → Prop) [DecidablePred S]
    (L : List (Fin r)) :
    ∃ C : Set E, IsCompact C ∧
      ∀ (φ : E → ℂ), IsBorelGood s φ → ∀ (e : ℕ → E) (n : ℕ) {B : ℝ},
        (∀ l ∈ C, ‖iteratedTranslationDifference n (fun j => φ (l * e j))‖ ≤ B) →
        ‖iteratedTranslationDifference n (fun j => stepFold U S L φ (e j))‖ ≤ B := by
  induction L with
  | nil =>
    refine ⟨{1}, isCompact_singleton, ?_⟩
    intro φ hφ e n B hB
    simpa only [stepFold_nil, one_mul] using hB 1 (mem_singleton 1)
  | cons k L ih =>
    obtain ⟨D, hD, hL⟩ := ih
    by_cases hk : S k
    · let h : (r - (k : ℕ)) + (k : ℕ) = r := Nat.sub_add_cancel k.isLt.le
      obtain ⟨C, hC, _, hrep⟩ := exists_compact_cut_representatives
        (K := K) (a := r - k) (b := k) (V := univ) Filter.univ_mem
      let lift X := U.lift h (Multiplicative.ofAdd X)
      refine ⟨(lift '' C) * D, (hC.image ((U.continuous_lift h).comp continuous_ofAdd)).mul hD, ?_⟩
      intro φ hφ e n B hB
      rw [stepFold_cons, ite_eq_left hk]
      apply hL (stepAverage U k φ) (hφ.stepAverage U hcent hm hker k) e n
      intro l hl
      refine norm_iteratedTranslationDifference_blockUnipotentAverage_le_of_periodic
        (U.continuous_lift h) hφ.1 (hφ.2.isRationallyPeriodic U h)
        (fun j => l * e j) hrep n ?_
      intro X hX
      simpa only [mul_assoc] using hB (lift X * l) (Set.mul_mem_mul (mem_image_of_mem lift hX) hl)
    · refine ⟨D, hD, ?_⟩
      intro φ hφ e n B hB
      rw [stepFold_cons, ite_eq_right hk]
      exact hL φ hφ e n hB

include hcent hm hker in
/-- A block constant term obeys a difference bound valid on all left translates in a single
compact set. -/
theorem exists_compact_blockConstantTerm_difference_bound (P : BlockShape r) :
    ∃ C : Set E, IsCompact C ∧
      ∀ (φ : E → ℂ), IsBorelGood s φ → ∀ (e : ℕ → E) (n : ℕ) {B : ℝ},
        (∀ l ∈ C, ‖iteratedTranslationDifference n (fun j => φ (l * e j))‖ ≤ B) →
        ‖iteratedTranslationDifference n (fun j => blockConstantTerm U P φ (e j))‖ ≤ B := by
  simpa only [blockConstantTerm_eq_stepFold] using
    exists_compact_stepFold_difference_bound U hcent hm hker
      (fun k : Fin r => IsCutStep P k) (List.finRange r)

end Langlands.Covering.GenuineAutomorphic
