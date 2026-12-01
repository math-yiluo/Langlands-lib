import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Shimura.LevelHeckeAlgebra

/-! # Commutativity of the Hecke algebra of a standard unramified chart level

The statement `UnramifiedChartHeckeCommutativeStatement σ n` says that at every place `p` of
`ℚ` where the CM field is unramified, the level `c.level ⊆ G(ℚ_p)` of every standard
unramified chart `c` has a commutative Hecke algebra `LevelHecke.LevelHeckeAlgebra R c.level`
over every commutative ring `R`. See `UnramifiedChartHeckeStatement.md`.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w t

namespace Langlands.Shimura.KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- **The Hecke algebra of a standard unramified chart level is commutative.** Let `p` be a
place of `ℚ` at which the CM field `K` is unramified and `c` a standard unramified chart of size
`n` at `p`. For every commutative ring `R`, the Hecke algebra `R[G(ℚ_p)/L]^L` of the chart level
`L = c.level` is commutative. For `n > 0` the level `L` is hyperspecial, and over `ℂ` this is
Tits 1979, §3.3.3, and Cartier 1979, §4.2, Corollary 4.1. For `n = 0` the algebra `A` is zero,
`L` is the whole group `G(ℚ_p) ≅ ℚ_pˣ`, and the Hecke algebra is `R`. -/
def UnramifiedChartHeckeCommutativeStatement : Prop :=
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), IsUnramifiedAt p K →
    ∀ (c : UnramifiedChart σ p n) (R : Type t) [CommRing R]
      (a b : LevelHecke.LevelHeckeAlgebra R c.level), a * b = b * a

end Langlands.Shimura.KottwitzUnramified
