import Langlands.GaloisCohomology.Field.KummerSequence
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.ArchimedeanPowerIndex
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex

/-! # Archimedean power quotients and their product -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global

open NumberField GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.GaloisCohomology (UnitsModPow)
open scoped Classical

variable {K : Type*} [Field K]

/-- The order of the sign quotient at infinity. -/
def archimedeanPowerIndex (n : ℕ) (w : InfinitePlace K) : ℕ :=
  if w.IsReal ∧ Even n then 2 else 1

theorem card_unitsModPow_infinitePlace (n : ℕ+) (w : InfinitePlace K) :
    Nat.card (UnitsModPow w.Completion n) = archimedeanPowerIndex n w :=
  card_infinitePlace_nthPowerQuotient n w

theorem finite_unitsModPow_infinitePlace (n : ℕ+) (w : InfinitePlace K) :
    Finite (UnitsModPow w.Completion n) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_unitsModPow_infinitePlace, archimedeanPowerIndex]
  split <;> decide

theorem prod_archimedeanPowerIndex_mul_degree [NumberField K] (n : ℕ+)
    (hζ : (primitiveRoots (n : ℕ) K).Nonempty) :
    (∏ w : InfinitePlace K, (archimedeanPowerIndex n w : ℝ)) *
      (n.val : ℝ) ^ Module.finrank ℚ K = (n.val : ℝ) ^ (2 * Fintype.card (InfinitePlace K)) := by
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, archimedeanPowerIndex] using
    congrArg (fun x : ℕ => (x : ℝ))
      (prod_infinitePlace_nthPowerIndex_mul_natDegree (K := K) n hζ)

end Langlands.ClassFieldTheory.Global
