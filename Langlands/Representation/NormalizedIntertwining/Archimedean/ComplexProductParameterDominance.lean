import Langlands.Representation.Archimedean.ComplexLanglandsConstituentDominance
import Langlands.Representation.NormalizedIntertwining.Archimedean.ProductParameterStatistic

/-! # Squared exponent dominance for complex standard modules -/

open scoped Matrix TensorProduct

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The shifted sum of squared real exponents decreases weakly on a complex
Langlands constituent, and strictly for a quotient of a proper stable subspace. -/
theorem complexLanglandsConstituentShiftedSquares {n : ℕ} {ds es : List ComplexCharacterData}
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (hdom : ComplexLanglandsConstituentDominanceStatement.{u})
    (hds : ds.length = n) (hes : es.length = n)
    (hordD : IsComplexLanglandsOrdered ds) (hordE : IsComplexLanglandsOrdered es)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hGK : IsComplexGKModule n ρ π) (hirr : IsIrreducibleGKModule ρ π)
    (hadm : IsAdmissibleGKModule ρ)
    {W : Submodule ℂ (complexStandardModuleBlock n ds).KFinite}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : (complexStandardModuleBlock n es).KFinite →ₗ[ℂ] V} (hp0 : p ≠ 0)
    (hp : IsComplexStandardIntertwining n ρ π es p) (v : ℝ) :
    complexParameterSquareSum es v ≤ complexParameterSquareSum ds v ∧
      (W ≠ ⊤ → complexParameterSquareSum es v < complexParameterSquareSum ds v) := by
  obtain ⟨htot, hpre, hstrict⟩ :=
    hdom n ds es hds hes hordD hordE V ρ π hGK hirr hadm W hW q hq p hp0 hp
  have hlen : (es.map fun d => d.exponent.re).length = (ds.map fun d => d.exponent.re).length := by
    simp only [List.length_map, hds, hes]
  have hanti : (es.map fun d => d.exponent.re).Pairwise (· ≥ ·) :=
    List.pairwise_map.mpr hordE
  obtain ⟨hle, hlt⟩ := sum_shifted_squares_of_prefix_le hlen hanti htot hpre v
  refine ⟨?_, fun h => ?_⟩
  · simpa only [complexParameterSquareSum, List.map_map, Function.comp_def] using hle
  · simpa only [complexParameterSquareSum, List.map_map, Function.comp_def] using hlt (hstrict h)

end Langlands.NormalizedIntertwining.Archimedean
