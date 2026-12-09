import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Global.CompactAdditiveAverageDifferences

/-! # Translation differences for averages along lifted cuts

The compact additive quotient of a cut is divisible. Consequently a vanishing cut average
bounds a function by the differences of its values at integer multiples of each representative.
The differences of an averaged function can themselves be estimated using the differences before
averaging.
-/

noncomputable section

universe u v

open MeasureTheory Set Langlands.Automorphic Langlands.GeneralLinear Langlands.Global

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {a b : ℕ}

/-- The entrywise reduction of an adelic cut matrix modulo the principal adeles, as a
continuous additive homomorphism. -/
def cutQuotientAddHom :
    Matrix (Fin a) (Fin b) (Adeles K) →ₜ+ Matrix (Fin a) (Fin b) (AdeleQuotient K) where
  toFun := matrixQuotientMap
  map_zero' := Matrix.ext fun _ _ => map_zero (adeleQuotientMap K)
  map_add' _ _ := Matrix.ext fun _ _ => map_add (adeleQuotientMap K) _ _
  continuous_toFun := (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous

/-- Multiplication by a positive integer is surjective on the additive cut quotient. -/
theorem cutQuotient_nsmul_surjective {j : ℕ} (hj : j ≠ 0) :
    Function.Surjective (fun q : Matrix (Fin a) (Fin b) (AdeleQuotient K) => j • q) := by
  intro q
  let X := matrixLift q
  let c : K := (j : K)⁻¹
  have hjK : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr hj
  refine ⟨cutQuotientAddHom (c • X), ?_⟩
  change j • cutQuotientAddHom (c • X) = q
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, show c = (j : K)⁻¹ from rfl,
    mul_inv_cancel₀ hjK, one_smul]
  exact matrixQuotientMap_matrixLift q

variable {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} [CompactSpace (AdeleQuotient K)]

/-- If the cut average at `e` is zero, a uniform bound on the differences of the cut translates
at `e` bounds the original value. Each class can be represented by any element of `C` above it. -/
theorem norm_le_of_blockUnipotentAverage_eq_zero_of_differences (U : UnipotentLiftFamily p s)
    (h : a + b = r) {φ : E → ℂ} (hφ : Continuous φ) (hrat : ∀ γ e, φ (s γ * e) = φ e)
    (e : E) (hzero : blockUnipotentAverage (U.lift h) φ e = 0)
    {C : Set (Matrix (Fin a) (Fin b) (Adeles K))}
    (hC : ∀ q : Matrix (Fin a) (Fin b) (AdeleQuotient K), ∃ X ∈ C, matrixQuotientMap X = q)
    (n : ℕ) {B : ℝ}
    (hB : ∀ X ∈ C, ‖iteratedTranslationDifference n
      (fun j => φ (U.lift h (Multiplicative.ofAdd (j • X)) * e))‖ ≤ B) : ‖φ e‖ ≤ B := by
  let Q := Matrix (Fin a) (Fin b) (AdeleQuotient K)
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := matrixQuotientHaar K a b
  have : μ.IsAddHaarMeasure := matrixQuotientHaar_isAddHaarMeasure K a b
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (matrixQuotientHaar K a b))
  let f : Q → ℂ := constantTermIntegrand (U.lift h) φ e
  have hf : Continuous f :=
    continuous_constantTermIntegrand (U.lift_rational h) hrat hφ (U.continuous_lift h) e
  have hmk (X : Matrix (Fin a) (Fin b) (Adeles K)) :
      f (cutQuotientAddHom X) = φ (U.lift h (Multiplicative.ofAdd X) * e) :=
    constantTermIntegrand_mk (U.lift_rational h) hrat e X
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

/-- A bound for the differences of a function at cut translates bounds the same differences
after averaging along the cut. The bound is required on one representative of each class. -/
theorem norm_iteratedTranslationDifference_blockUnipotentAverage_le (U : UnipotentLiftFamily p s)
    (h : a + b = r) {φ : E → ℂ} (hφ : Continuous φ) (hrat : ∀ γ e, φ (s γ * e) = φ e)
    (e : ℕ → E) {C : Set (Matrix (Fin a) (Fin b) (Adeles K))}
    (hC : ∀ q : Matrix (Fin a) (Fin b) (AdeleQuotient K), ∃ X ∈ C, matrixQuotientMap X = q)
    (n : ℕ) {B : ℝ}
    (hB : ∀ X ∈ C, ‖iteratedTranslationDifference n
      (fun j => φ (U.lift h (Multiplicative.ofAdd X) * e j))‖ ≤ B) :
    ‖iteratedTranslationDifference n (fun j => blockUnipotentAverage (U.lift h) φ (e j))‖ ≤ B := by
  let Q := Matrix (Fin a) (Fin b) (AdeleQuotient K)
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := matrixQuotientHaar K a b
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (matrixQuotientHaar K a b))
  let f (j : ℕ) := constantTermIntegrand (U.lift h) φ (e j)
  have hI (j : ℕ) : Integrable (f j) μ :=
    integrable_constantTermIntegrand (U.lift_rational h) hrat hφ (U.continuous_lift h) (e j)
  change ‖iteratedTranslationDifference n (fun j => ∫ q, f j q ∂μ)‖ ≤ B
  rw [← integral_iteratedTranslationDifference hI]
  have hbound (q : Q) : ‖iteratedTranslationDifference n (fun j => f j q)‖ ≤ B := by
    obtain ⟨X, hX, hXq⟩ := hC q
    subst q
    have hmk (j : ℕ) : f j (matrixQuotientMap X) = φ (U.lift h (Multiplicative.ofAdd X) * e j) :=
      constantTermIntegrand_mk (U.lift_rational h) hrat (e j) X
    simpa only [hmk] using hB X hX
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hbound)

end Langlands.Covering.GenuineAutomorphic
