import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # Spherical constituents of restricted similitude principal series

Let `D` be a central simple unitary datum over the CM extension `K / E`, `p` a finite place of
`ℚ` unramified in `K`, and `c` a standard unramified chart of the similitude group `G` at `p`.
The unitary group `G₀ = D.rationalUnitaryGroupScheme` is the kernel of the multiplier, and the
chart restricts to `G₀(ℚ_p)` (`Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`). This file
states that a representation `τ` of `G₀(ℚ_p)` with a nonzero vector fixed by the hyperspecial
subgroup `unitaryLevel c` which is a subquotient both of the restriction to `G₀(ℚ_p)` of the
unramified principal series of `G(ℚ_p)` attached to `ξ` and of the unramified principal series
of `G₀(ℚ_p)` attached to `ξ'` has the same base-change Satake parameters for `ξ'` and `ξ` at
every place of `K` above `p` (`UnitaryRestrictedSphericalMatchingStatement`).

Clozel compares the unramified components of the similitude representation and of the descended
representation of the unitary group through the restriction from `G(ℚ_p)` to `G₀(ℚ_p)`
(*Représentations galoisiennes associées aux représentations automorphes autoduales de `GL(n)`*,
Publ. Math. IHÉS 73 (1991), §5.2: the homomorphism of unramified Hecke algebras after (5.17) on
printed p. 138, and (5.19)–(5.24) on pp. 139–140). This statement is the local step of that
comparison, in the coordinates of the chart. The file states the result and does not prove it. See `UnitaryRestrictedSphericalMatchingStatement.md`.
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

/-- **Spherical constituents of restricted similitude principal series.** For every finite
place `p` of `ℚ` unramified in `K`, every standard unramified chart `c` of the similitude group
`G` at `p`, every unramified character `ξ` of the diagonal torus of `G(ℚ_p)` and every
unramified character `ξ'` of the diagonal torus of `G₀(ℚ_p)`: if a complex representation `τ`
of `G₀(ℚ_p)` has a nonzero vector fixed by `unitaryLevel c`, is a subquotient of the
restriction to `G₀(ℚ_p)` (along `D.unitaryLocalInclusion p`) of the unramified principal series
`c.principalSeries ξ` of `G(ℚ_p)`, and is a subquotient of the unramified principal series
`unitaryPrincipalSeries c ξ'` of `G₀(ℚ_p)`, then at every place `w` of `K` above `p` the
base-change Satake parameters agree:
`unitaryBaseChangeEigenvalues c ξ' w = c.baseChangeEigenvalues ξ w`. -/
def UnitaryRestrictedSphericalMatchingStatement : Prop :=
  ∀ (p : Langlands.Global.FinitePlace ℚ), IsUnramifiedAt p K →
  ∀ (c : UnramifiedChart D.toSecondKindInvolution p n)
    (ξ : c.torus →* ℂˣ) (ξ' : unitaryTorus c →* ℂˣ)
    (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y),
    c.IsUnramifiedCharacter ξ →
    IsUnitaryUnramifiedCharacter c ξ' →
    Langlands.fixedVectors τ (unitaryLevel c) ≠ ⊥ →
    KottwitzUnramified.IsSubquotientOf
      ((c.principalSeries ξ).representation.comp (D.unitaryLocalInclusion p)) τ →
    KottwitzUnramified.IsSubquotientOf (unitaryPrincipalSeries c ξ').representation τ →
    ∀ w : FinitePlacesAbove K p,
      unitaryBaseChangeEigenvalues c ξ' w = c.baseChangeEigenvalues ξ w

end Langlands.Shimura.CentralSimpleUnitaryData
