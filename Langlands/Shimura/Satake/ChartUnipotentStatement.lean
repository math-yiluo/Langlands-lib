import Langlands.Shimura.Satake.ChartValuation

/-! # The unipotent subgroup and the zero slice of the chart valuation -/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Global.AdelicFunctoriality

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- The kernel of the diagonal projection, viewed as a subgroup of the local points. -/
def chartUnipotent (c : UnramifiedChart σ p n) : Subgroup (LocalPoints σ p) :=
  c.torusProjection.ker.map c.borel.subtype

/-- The chart's unipotent subgroup is the closed subgroup of upper unitriangular
points of multiplier one. Its intersection with the level is compact open, and
its image in the level quotient is the zero slice of the chart valuation. -/
def ChartUnipotentStatement (c : UnramifiedChart σ p n)
    (hp : IsUnramifiedAt p K) (hn : 0 < n) : Prop :=
  (∀ g : LocalPoints σ p, g ∈ chartUnipotent c ↔
    g ∈ c.borel ∧ g.1.2 = 1 ∧ ∀ w i, (pointUnit c.charts g : MatrixProduct K p n) w i i = 1) ∧
  IsClosed (chartUnipotent c : Set (LocalPoints σ p)) ∧
  IsOpen (c.level.subgroupOf (chartUnipotent c) : Set (chartUnipotent c)) ∧
  IsCompact (c.level.subgroupOf (chartUnipotent c) : Set (chartUnipotent c)) ∧
  ∀ q : LocalPoints σ p ⧸ c.level,
    (chartValuation c hp hn).coset q = 0 ↔
      ∃ u : chartUnipotent c, ((u : LocalPoints σ p) : LocalPoints σ p ⧸ c.level) = q

end Langlands.Shimura.KottwitzUnramified.Satake
