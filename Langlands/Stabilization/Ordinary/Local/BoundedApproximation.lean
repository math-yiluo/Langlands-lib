import Langlands.Global.IdeleClosedSubgroupDensity
import Langlands.Galois.QuadraticPatchingStatement
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Weak approximation with boundedness away from split places -/

open Langlands.Global Langlands.Global.IdeleDensity Filter
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- The diagonal of the elements integral and invertible away from `S ∪ U`,
viewed at the archimedean places and at `S`. -/
def boundedDiagonal {K : Type u} [Field K] [NumberField K] (S : Finset (FinitePlace K))
    (U : Set (FinitePlace K)) : Set (LocalUnits (K := K) S) :=
  localDiagonal S '' {a : Kˣ | ∀ v ∉ S, v ∉ U →
    finiteIdeleProjection K v (diagonalUnits K a) ∈ (v.adicCompletionIntegers K).units}

/-- Approximation with unrestricted denominators and zeros at almost all primes
of prime absolute norm. In particular one may allow them just above completely
split places for a Galois extension lower in the tower, with finite exclusions. -/
def BoundedApproximationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (S : Finset (FinitePlace K)),
    (∀ U : Set (FinitePlace K), (∀ᶠ v : FinitePlace K in cofinite,
      v.asIdeal.absNorm.Prime → v ∈ U) → Dense (boundedDiagonal S U)) ∧
    ∀ (E : Type v) [Field E] [NumberField E] [Algebra E K]
      (F : Type w) [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
      (V : Finset (FinitePlace F)) (B : Finset (FinitePlace E)),
      Dense (boundedDiagonal S {v | v.under (𝓞 E) ∉ B ∧
        (v.under (𝓞 E)).under (𝓞 F) ∉ V ∧
        SplitsCompletelyAt (N := E) ((v.under (𝓞 E)).under (𝓞 F))})

end Langlands.Stabilization.Ordinary.Local
