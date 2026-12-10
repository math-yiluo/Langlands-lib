import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# The twisted Euler–Poincaré number of the cohomological representation of `GL_n(ℂ)`

For the involution `θ(g) = (J g* J)⁻¹` of `GL_n(ℂ)` (`J` Hermitian), a strictly decreasing
weight `κ` and the irreducible finite-dimensional representation `ξ` of highest weight
`(κ, -w₀κ)`, extended by `θ_ξ` with `θ_ξ² = 1`: a unitary irreducible representation `P`
with the infinitesimal character of `(-w₀κ, κ)`, the dual of `ξ`, has twisted
Euler–Poincaré number `ep(θ, P ⊗ ξ; I, θ_ξ) = ±2^n` for every intertwiner `I` of `P` with
`P ∘ θ` with `I² = 1` (Clozel 1991, Proposition 3.5, (3.12)); a unitary irreducible `P`
without this infinitesimal character has twisted Euler–Poincaré number `0`, because its
cohomology vanishes (Borel–Wallach 2000, I.4.2).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe w w₂

/-- **The twisted Euler–Poincaré number of the cohomological representation of `GL_n(ℂ)`**
(Clozel 1991, Proposition 3.5 and its proof, (3.11)–(3.12), printed pp. 110–111, for the
value `±2^n`; Borel–Wallach 2000, I.4.1–4.2, printed p. 15, for the vanishing). Let
`σ(X) = J X* J` with `J` Hermitian, `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), and `R` the structure
of linear real reductive group of `GL_n(ℂ) = (Unit → M_n(ℂ))ˣ` with `toUnits` the identity
and `†` the conjugate transpose, so that `K = U(n)`; `dθ` is the complexified differential
`X ↦ -σ(X)`. Let `κ` be strictly decreasing, and `F` a finite-dimensional continuous
representation of `GL_n(ℂ)` whose differential, as a representation `ξ` of
`𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (`complexification`), is irreducible of highest weight `(κ, -w₀κ)`; let
`(ρF, dF)` be its Harish-Chandra module and `θ_F` an operator with `θ_F F(g) = F(θ g) θ_F` and
`θ_F² = 1`, `θ_FK` its restriction. Let `P` be a unitary irreducible representation of
`GL_n(ℂ)`, `V` a Hilbert representation isomorphic to `P`, `(ρK, dρ)` the Harish-Chandra module
of `V`, `I` a bounded operator with `I V(g) = V(θ g) I` and `I² = 1`, `IK` its restriction,
and `e = ep(θ, V ⊗ F; IK ⊗ θ_FK)` (`HasTwistedEulerPoincare`). Then `e = 2^n` or `e = -2^n` if
`P` has the infinitesimal character of highest weight `(-w₀κ, κ)` (`baseChangeWeight κ`),
and `e = 0` if it does not. -/
def TwistedEulerPoincareValueStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)), (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ κ : Fin n → ℤ, StrictAnti κ →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space),
    IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)) →
    (∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0) →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space),
    (∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space),
    (∀ (g : ComplexGroup n) (x : V.Space), U (V.action g x) = P.action g (U x)) →
  ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
    IsHarishChandraModuleOf R V.toFrechet ρK dρ →
  ∀ (I : V.Space →L[ℂ] V.Space),
    (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
    I ∘L I = ContinuousLinearMap.id ℂ V.Space →
  ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
    (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
  ∀ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e →
    (HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) →
      e = 2 ^ n ∨ e = -2 ^ n) ∧
    (¬ HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) → e = 0)

end Langlands.RealReductive
