import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # Spherical subquotients of unramified principal series of the unitary group

Let `D` be a central simple unitary datum over the CM extension `K / E`, `p` a finite place of
`ℚ` unramified in `K`, `c` a standard unramified chart of the similitude group at `p`, and
`G₀ = D.rationalUnitaryGroupScheme` the unitary group. This file states that the base-change
Satake parameters of an unramified character of the diagonal torus of `G₀(ℚ_p)` are determined
by any subquotient of its unramified principal series that has a nonzero vector fixed by the
hyperspecial subgroup `unitaryLevel c` (`UnitarySphericalParameterUniquenessStatement`).

This is the uniqueness half of the classification of spherical representations by the Satake
isomorphism (Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math.
33, part 1 (1979), §4.2 Theorem 4.1 and Corollary 4.2, printed pp. 148–149, and §4.4
properties (b) and (d), printed p. 152), read in the coordinates of the chart. The file states
the result and does not prove it. See `UnitarySphericalParameterUniquenessStatement.md`.
-/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **Uniqueness of the base-change parameters of a spherical subquotient.** For every finite
place `p` of `ℚ` unramified in `K`, every standard unramified chart `c` of the similitude group
at `p` and all unramified characters `ξ₁`, `ξ₂` of the diagonal torus of `G₀(ℚ_p)`: if a
complex representation `τ` of `G₀(ℚ_p)` has a nonzero vector fixed by `unitaryLevel c` and is a
subquotient both of the unramified principal series `unitaryPrincipalSeries c ξ₁` and of
`unitaryPrincipalSeries c ξ₂`, then at every place `w` of `K` above `p` the base-change Satake
parameters agree: `unitaryBaseChangeEigenvalues c ξ₁ w = unitaryBaseChangeEigenvalues c ξ₂ w`. -/
def UnitarySphericalParameterUniquenessStatement : Prop :=
  ∀ (p : Langlands.Global.FinitePlace ℚ), IsUnramifiedAt p K →
  ∀ (c : UnramifiedChart D.toSecondKindInvolution p n)
    (ξ₁ ξ₂ : unitaryTorus c →* ℂˣ)
    (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y),
    IsUnitaryUnramifiedCharacter c ξ₁ →
    IsUnitaryUnramifiedCharacter c ξ₂ →
    Langlands.fixedVectors τ (unitaryLevel c) ≠ ⊥ →
    KottwitzUnramified.IsSubquotientOf (unitaryPrincipalSeries c ξ₁).representation τ →
    KottwitzUnramified.IsSubquotientOf (unitaryPrincipalSeries c ξ₂).representation τ →
    ∀ w : FinitePlacesAbove K p,
      unitaryBaseChangeEigenvalues c ξ₁ w = unitaryBaseChangeEigenvalues c ξ₂ w

end Langlands.Shimura.CentralSimpleUnitaryData
