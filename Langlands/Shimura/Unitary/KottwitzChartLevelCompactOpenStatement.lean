import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Shimura.Unitary.Adelic

/-! # The chart level is a compact open subgroup

Let `c` be an unramified chart of positive rank at a finite place `p` of `ℚ` for the
similitude group `G` of an algebra with an involution of the second kind. The chart level
`c.level`, the points of `G(ℚ_p)` whose matrix coordinates and those of their inverse are
integral, is open and compact in `G(ℚ_p)`. This file states the proposition and does not prove
it. See `KottwitzChartLevelCompactOpenStatement.md`.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- **The chart level is compact open.** Let `0 < n`. For every finite place `p` of `ℚ` and
every unramified chart `c` at `p`, the chart level `c.level` (the points `g` of
`G(ℚ_p) = LocalPoints σ p` such that the matrix coordinates of `g` and of `g⁻¹` lie in
`∏_{w ∣ p} M_n(O_w)`) is an open and compact subset of `G(ℚ_p)`. -/
def ChartLevelCompactOpenStatement : Prop :=
  0 < n → ∀ (p : HeightOneSpectrum (𝓞 ℚ)) (c : UnramifiedChart σ p n),
    IsOpen (c.level : Set (LocalPoints σ p)) ∧ IsCompact (c.level : Set (LocalPoints σ p))

end Langlands.Shimura.KottwitzUnramified
