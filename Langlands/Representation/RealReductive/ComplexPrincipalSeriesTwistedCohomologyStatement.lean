import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Representation.RealReductive.TwistedEulerPoincareValueStatement
import Mathlib.LinearAlgebra.ExteriorPower.Basic

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- Cohomology of the regular unitary minimal principal series with matching finite
coefficients, together with the action of the compact Cartan involution. -/
def ComplexPrincipalSeriesTwistedCohomologyStatement : Prop :=
  ∀ (n : ℕ) (κ : Fin n → ℤ), StrictAnti κ →
  ∀ (χ : Fin n → ComplexCharacterData),
    (∀ i, (χ i).exponent = 0) →
    (∀ i, (χ i).weight = 2 * baseChangeWeight κ false i + (n : ℤ) - 1 - 2 * (i : ℕ)) →
  ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
  ∀ (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ),
    (∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n)) →
    (∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ())) →
  let ds := List.ofFn χ
  let M := kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
  let ρ := (complexStandardRep n ds).comp eK.toMonoidHom
  let π := (complexStandardLie n ds).comp eL.toLieHom
  ∀ (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -compactInvolution n (X : MatrixAlgebra n) →
      D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρF : Representation ℂ R.maximalCompact W)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W),
    R.IsGKModule ρF dF →
  ∀ (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W),
    IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)) →
    (∀ X : R.lieAlgebra, dF ((1 : ℂ) ⊗ₜ[ℝ] X) = ξ (complexification (X : MatrixAlgebra n))) →
  ∀ (I : M →ₗ[ℂ] M) (A : W →ₗ[ℂ] W),
    I.comp I = LinearMap.id → A.comp A = LinearMap.id →
    (∀ k x, I (ρ k x) = ρ k (I x)) →
    (∀ k x, A (ρF k x) = ρF k (A x)) →
    (∀ X x, I (π (D X) x) = π X (I x)) →
    (∀ X x, A (dF (D X) x) = dF X (A x)) →
  let r := n * (n - 1) / 2
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ q : ℕ,
    let H := R.cohomologyWithCoefficients ρ π ρF dF q
    (q < r → Subsingleton H) ∧
    (r ≤ q → Nonempty (H ≃ₗ[ℂ] ⋀[ℂ]^(q - r) (Fin n → ℂ))) ∧
    R.IsTwistedCohomologyOperator ρ π ρF dF D.toLinearMap (TensorProduct.map I A) q
      ((ε * (-1 : ℂ) ^ (q - r)) • (LinearMap.id : H →ₗ[ℂ] H))

end Langlands.RealReductive
