import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule

/-!
# Finite length of complex standard modules

`ComplexStandardFiniteLengthStatement` says that the `U(n)`-finite functions of the complex
standard module of a list of `n` characters of `ℂˣ` satisfy the ascending and the descending
chain conditions on subspaces stable under right translation by `U(n)` and under the right
derivatives of `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`. With `gkCompositionSeries` this gives a finite composition
series of every stable interval. This file states the proposition and does not prove it.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean

/-- Finite length of complex standard modules. For every list `ds` of `n` complex character
data, the lattice of subspaces of the `U(n)`-finite functions of the standard module of `ds`
that are stable under both `complexStandardRep n ds` and `complexStandardLie n ds` satisfies
the descending chain condition (`WellFoundedLT`) and the ascending chain condition
(`WellFoundedGT`). -/
def ComplexStandardFiniteLengthStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData), ds.length = n →
    WellFoundedLT (GKStableSubspaces (complexStandardRep n ds) (complexStandardLie n ds)) ∧
      WellFoundedGT (GKStableSubspaces (complexStandardRep n ds) (complexStandardLie n ds))

end Langlands.Archimedean
