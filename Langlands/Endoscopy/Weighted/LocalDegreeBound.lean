import Langlands.Endoscopy.Weighted.FiniteExceptions
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction

/-! # Bounding the degree of a finite completion -/

namespace Langlands.Endoscopy.Weighted

open Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- The degree over the rational p-adic field is bounded by the number field degree. -/
theorem localDegreeBound : LocalDegreeBoundStatement := by
  intro k _ _ v
  let := padicAlgebra v
  let w : FinitePlacesAbove k (rationalPlace v) := ⟨v, liesOver_rationalPlace v⟩
  let d := fun q : FinitePlacesAbove k (rationalPlace v) =>
    Module.finrank ((rationalPlace v).adicCompletion ℚ) (q.1.adicCompletion k)
  calc
    completionDegree v = d w :=
      Algebra.finrank_eq_of_equiv_equiv
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (rationalPlace v)).symm.toRingEquiv
        (RingEquiv.refl _) rfl
    _ ≤ ∑ q, d q :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    _ ≤ Module.finrank ℚ k := finiteLocalDegree_sum_le (rationalPlace v)

end Langlands.Endoscopy.Weighted
