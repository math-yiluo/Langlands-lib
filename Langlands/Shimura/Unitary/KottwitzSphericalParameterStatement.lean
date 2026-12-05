import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Existence of principal-series parameters for spherical representations

Let `c` be an unramified chart of positive rank at a finite place `p` of `ℚ` for the
similitude group `G` of an algebra with an involution of the second kind. An admissible
representation of `G(ℚ_p)` over a field `L` that has a nonzero vector fixed by the chart level
and is irreducible over an algebraically closed field `Ω ⊇ L` of characteristic zero has a
principal-series parameter with values in `Ω` (Cartier, *Representations of p-adic groups: a
survey*, Corvallis Part I (1979), §4.2–4.4). This file states the proposition and does not
prove it. See `KottwitzSphericalParameterStatement.md`.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w uL uV uΩ

namespace Langlands.Shimura.KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- **Existence of principal-series parameters** (Cartier, *Representations of p-adic groups:
a survey*, Corvallis Part I (1979), §4.2, Theorem 4.1 and Corollary 4.2, and §4.3–4.4,
Theorems 4.2 and 4.3 and property (d) of the spherical principal series, printed
pp. 147–152). Let `0 < n`. For every finite place `p` of `ℚ`, every unramified chart `c` at
`p`, every field `L`, every algebraically closed field `Ω` of characteristic zero with an
`L`-algebra structure and every admissible smooth representation `π` of `G(ℚ_p)` over `L`
with `UnramifiedChart.IsSphericalIrreducible Ω π` (`K` is unramified at `p`, `Ω ⊗_L π` is
irreducible, and `π` has a nonzero `c.level`-fixed vector), there is a character `ξ` of the
chart torus with values in `Ωˣ` with `UnramifiedChart.HasPrincipalSeriesParameter π ξ`: `ξ`
is unramified and `Ω ⊗_L π` is a subquotient of the unnormalized principal series
`Ind_B^G(ξ)` over `Ω`. -/
def SphericalParameterExistenceStatement : Prop :=
  0 < n → ∀ (p : HeightOneSpectrum (𝓞 ℚ)) (c : UnramifiedChart σ p n)
    (L : Type uL) [Field L] (Ω : Type uΩ) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra L Ω] (π : SmoothRep.{uL, w, uV} L (LocalPoints σ p)),
    π.IsAdmissible → c.IsSphericalIrreducible Ω π →
      ∃ ξ : c.torus →* Ωˣ, c.HasPrincipalSeriesParameter π ξ

end Langlands.Shimura.KottwitzUnramified
