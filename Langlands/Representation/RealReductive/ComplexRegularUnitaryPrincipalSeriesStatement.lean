import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

/-- For strictly decreasing `κ`, the unitary irreducible representation with the
infinitesimal character of `(-w₀κ, κ)` has the normalized minimal principal-series
Harish-Chandra module with torus character of angular weight `2(-w₀κ + ρ)`.
The comparison intertwines the compact actions and the infinitesimal actions of
real matrices. See Badulescu–Renard 2010, Theorem 7.2 and Proposition 9.1, printed
pp. 1130 and 1132, and Clozel 1991, (3.3)–(3.5), printed p. 109. -/
def ComplexRegularUnitaryPrincipalSeriesStatement (n : ℕ) : Prop :=
  ∀ (κ : Fin n → ℤ), StrictAnti κ →
  ∀ (P : ComplexGroupRepresentation n),
    HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) →
    ∃ χ : Fin n → ComplexCharacterData,
      (∀ i, (χ i).exponent = 0) ∧
      (∀ i, (χ i).weight = 2 * baseChangeWeight κ false i + (n : ℤ) - 1 - 2 * (i : ℕ)) ∧
      let ds := List.ofFn χ
      ∃ S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
          ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule,
        (∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (g : ComplexGroup n),
          (k : Matrix (Fin n) (Fin n) ℂ) = matrixOf g →
          ∀ x, (S (complexStandardRep n ds k x) : P.Space) = P.action g (S x : P.Space)) ∧
        ∀ (X : MatrixAlgebra n) x,
          S (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X ()) x) =
            P.lie (complexification X) (S x)

end Langlands.RealReductive
