import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Unitary Hilbert model of a complex minimal principal series
-/

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LocalFactor.Archimedean Langlands.Shimura.ClozelRealPlace

/-- A normalized minimal principal series of `GL_n(ℂ)` induced from unitary
characters has an irreducible unitary Hilbert model. Its compact-finite vectors
carry the compact and Lie algebra actions of the standard module in the given
order of the characters. -/
def ComplexUnitaryPrincipalSeriesModelStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData), ds.length = n →
    (∀ d ∈ ds, d.exponent.re = 0) →
    ∃ (P : ComplexGroupRepresentation n)
      (S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
        ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule),
      (∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (g : ComplexGroup n),
        (k : Matrix (Fin n) (Fin n) ℂ) = matrixOf g →
        ∀ x, (S (complexStandardRep n ds k x) : P.Space) = P.action g (S x : P.Space)) ∧
      ∀ (X : MatrixAlgebra n) x,
        S (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X ()) x) =
          P.lie (complexification X) (S x)

end Langlands.RealReductive
