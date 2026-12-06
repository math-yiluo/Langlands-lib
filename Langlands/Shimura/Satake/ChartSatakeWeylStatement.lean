import Langlands.Shimura.Satake.CartanSatake
import Langlands.Shimura.Satake.ChartWeyl
import Langlands.Shimura.Unitary.KottwitzBaseChange

/-! # Weyl comparison for chart double-coset coefficients -/

open NumberField IsDedekindDomain

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open SatakeAlgebra

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- The unnormalized Satake coefficients of a chart double-coset indicator
transform by the square-root prime factor along Weyl orbits. -/
def ChartSatakeWeylStatement (c : UnramifiedChart σ p n)
    (hp : IsUnramifiedAt p K) (hn : 0 < n) : Prop :=
  ∀ (g : LocalPoints σ p) (hfin : (doubleCosets c.level g).Finite)
    (s : localWeylGroup E K p n) (m : localCocharacters E K p n),
    let b := (chartValuation c hp hn).satake ℂ (doubleCosetElement ℂ c.level g hfin)
    b.coeff (s • m) = (↑((complexSqrtPrime p).1 ^ weylExponent s m) : ℂ) * b.coeff m

end Langlands.Shimura.KottwitzUnramified.Satake
