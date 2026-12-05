import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.Shimura.LevelHeckeAlgebra

/-! # Hecke characters of the chart level come from unramified principal series

Let `c` be an unramified chart of positive rank at a finite place `p` of `ℚ`, unramified in
`K`. Every character of the Hecke algebra of the chart level with values in an algebraically
closed field `Ω` of characteristic zero is the character by which the Hecke algebra acts on a
nonzero `c.level`-fixed vector of the unnormalized principal series `c.principalSeries ξ` for
an unramified character `ξ` of the chart torus (Cartier, *Representations of p-adic groups: a
survey*, Corvallis Part I (1979), §4.2, Corollary 4.2, with the formulas (33)–(35) of §4.3).
This file states the proposition and does not prove it. See
`KottwitzSatakeCharacterStatement.md`.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w uΩ

namespace Langlands.Shimura.KottwitzUnramified

open LevelHecke

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- **Hecke characters of the chart level are realized by unramified principal series**
(Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I (1979), §4.2,
Theorem 4.1 and Corollary 4.2, printed pp. 147–149, and §4.3, formulas (33)–(35), printed
p. 150). Let `0 < n`, `p` a finite place of `ℚ` unramified in `K`, `c` an unramified chart at
`p`, and `Ω` an algebraically closed field of characteristic zero. For every `Ω`-algebra
homomorphism `ω` from the Hecke algebra `LevelHeckeAlgebra Ω c.level` to `Ω` there are a
character `ξ : c.torus →* Ωˣ`, trivial on the points of the torus in `c.level`, and a nonzero
`c.level`-fixed vector `f` of the unnormalized principal series `c.principalSeries ξ` on which
every element `a` of the Hecke algebra acts by the scalar `ω a`. -/
def SphericalHeckeCharacterRealizationStatement : Prop :=
  0 < n → ∀ (p : HeightOneSpectrum (𝓞 ℚ)), IsUnramifiedAt p K →
    ∀ (c : UnramifiedChart σ p n) (Ω : Type uΩ) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
      (ω : LevelHeckeAlgebra Ω c.level →ₐ[Ω] Ω),
      ∃ ξ : c.torus →* Ωˣ, c.IsUnramifiedCharacter ξ ∧
        ∃ f : fixedVectors (c.principalSeries ξ).representation c.level, f ≠ 0 ∧
          ∀ a : LevelHeckeAlgebra Ω c.level, a • f = ω a • f

end Langlands.Shimura.KottwitzUnramified
