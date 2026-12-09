# The `p`-adic twisted coset condition in unramified charts

The module `Langlands.Shimura.Unitary.PadicTwistedChartCoset` proves the integral twisted coset
condition for the group `∏_{w | p} GL_n(K_w)` twisted by `θ(x) = ρ(x)⁻¹`, where `ρ` is the
involution of a central simple unitary datum transported to the matrix charts at the places of
the CM field `K` above a rational prime `p`. Let `δ` be an integral unit whose twisted norm
`N(δ) = δ θ(δ)` is integral regular at every place above `p`. If `K` is unramified at `p` and
the charts form an unramified chart, every `x` with `x⁻¹ δ θ(x)` an integral unit is `c k` with
`c` in the twisted centralizer `{c : c⁻¹ δ θ(c) = δ}` of `δ` and `k` an integral unit. This is
one inclusion, the form of `IsTwistedCosetCondition`, and not an equality of sets. It is the
twisted counterpart, on the `GL_n` side of the base change comparison, of the unitary coset
condition of [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md).

## Setting

`M = MatrixProduct K v n = ∏_{w | p} M_n(K_w)`, with `v = rationalPrimePlace p`, and
`integralMatrixOrder p K n = ∏_w M_n(O_w)`. For a second-kind involution `σ` and charts `φ`,
`ρ = padicMatrixInvolution σ φ` is the involution of `M` transported from `ℚ_p ⊗[ℚ] A`;
`ρ.inverseUnits` is `θ(x) = ρ(x)⁻¹` on `Mˣ`, and `ρ.twistedNorm δ = δ θ(δ)`.
From [`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md): `integralMatrixUnits p K n`
is the group of units `g` with `g` and `g⁻¹` in `∏_w M_n(O_w)`, and `IsIntegralRegular g` says
that the component of `g` at every place above `p` lies in `GL_n(O_w)` and has characteristic
polynomial separable over `O_w`.

From [`UnitarySphericalFundamentalLemma`](UnitarySphericalFundamentalLemma.md), for a central
simple unitary datum `D` and an unramified chart `c` at `p`: `LinearPoints K n p = Mˣ`,
`linearLevel K n p` is the subgroup `(integralMatrices K v n).toSubmonoid.units`,
`chartTwist c` is the automorphism `x ↦ σ_p(x)⁻¹` of `Mˣ`, with `σ_p` the involution of
`ℚ_p ⊗[ℚ] A` read in the charts of `c`, and `twistedNorm c δ = δ * chartTwist c δ`.

## The twisted coset condition in matrix charts

In the namespace `Langlands.Shimura.KottwitzUnramified.PadicCharts`:

- `isTwistedCosetCondition_padicTwisted_integral`: assume `ρ` maps `∏_w M_n(O_w)` into itself
  (`hstable`), every conjugation-fixed place `w` above `p` carries `a, b ∈ O_w` with
  `(a - ā) b = 1` (`hfixed`), `δ ∈ integralMatrixUnits p K n` (`hδ`) and
  `IsIntegralRegular (ρ.twistedNorm δ)` (`hN`). Then
  `IsTwistedCosetCondition ρ.inverseUnits δ (integralMatrixUnits p K n)` holds.

  Proof: this is `isTwistedCosetCondition_inverseUnits_subalgebraUnits` of
  [`TwistedSubalgebraCoset`](../../TraceFormula/TwistedSubalgebraCoset.md) over `O = ℤ_p`, for
  the subalgebra `∏_w M_n(O_w)`, which is a finite `ℤ_p`-module. Its inputs are: the coset
  condition at `N(δ)` in `Mˣ`, from `isTwistedCosetCondition_integralMatrixUnits` and `hN`;
  commutativity of the integral elements commuting with `N(δ)`, from
  `commute_of_isIntegralRegular` and `hN`; `hstable`; the identity automorphism of `ℤ_p`, as
  `ρ` is `ℚ_p`-linear; and the central element. By `exists_scalar_sub_involution_unit` and
  `hfixed` there are integral scalars `t = (t_w)` and `s = (s_w)` with
  `(t_w - c_w(t_{w̄})) s_w = 1` at every place, where `c_w` is the completed conjugation from
  `K_{w̄}` to `K_w`; let `τ` be the central element of `M` with scalar components `t_w`. By
  `padicMatrixInvolution_scalars`, `ρ(τ)` is the scalar family `(c_w(t_{w̄}))_w`, which is
  central, so `δ ρ(τ) δ⁻¹ = ρ(τ)` (`twistLinear_eq_apply_of_commute`), and `τ - δ ρ(τ) δ⁻¹`
  has the integral inverse with scalar components `s_w`.
- `isTwistedCosetCondition_padicTwisted_integral_of_unramifiedChart`: for an unramified chart
  `c` (`UnramifiedChart σ v n`) and `K` unramified at `p` (`hunr`), the hypotheses `hstable`
  and `hfixed` hold, by `padicMatrixInvolution_mem_integralMatrixOrder` of
  [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md) and
  `hasFixedPlaceUnitDifference_of_isUnramifiedAt` of
  [`PadicUnitaryUnramifiedCoset`](PadicUnitaryUnramifiedCoset.md); so the twisted coset
  condition holds for every `δ ∈ integralMatrixUnits p K n` with
  `IsIntegralRegular (ρ.twistedNorm δ)`, `ρ = padicMatrixInvolution σ c.charts`.

## The chart twist

In the namespace `Langlands.Shimura.UnitaryFundamentalLemma`, for a central simple unitary
datum `D` and an unramified chart `c` of `D.toSecondKindInvolution` at `p`:

- `chartTwist_eq_inverseUnits`: `chartTwist c x = ρ.inverseUnits x` for
  `ρ = padicMatrixInvolution D.toSecondKindInvolution c.charts`. Both sides are
  `chartEquiv (σ_p ((chartEquiv)⁻¹ x⁻¹))`, with `σ_p` the involution of `ℚ_p ⊗[ℚ] A`; this is
  `padicMatrixInvolution_eq_transportedInvolution` of
  [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md).
- `twistedNorm_eq`: hence `twistedNorm c δ = ρ.twistedNorm δ`.
- `linearLevel_eq_integralMatrixUnits`: `linearLevel K n p = integralMatrixUnits p K n`; both
  are the units `g` with `g` and `g⁻¹` integral at every place above `p`.
- `IsIntegralTwistedRegular c δ` (definition): `δ ∈ linearLevel K n p` and
  `IsIntegralRegular (twistedNorm c δ)`, that is, `δ` is an integral unit and the component of
  `δ θ(δ)` at every place above `p` lies in `GL_n(O_w)` and has characteristic polynomial
  separable over `O_w`.
- `isTwistedCosetCondition_chartTwist_linearLevel` (main theorem): if `K` is unramified at `p`
  (`hunr`) and `IsIntegralTwistedRegular c δ`, then
  `IsTwistedCosetCondition (chartTwist c) δ (linearLevel K n p)`: every `x` with
  `x⁻¹ δ θ(x) ∈ linearLevel K n p` is `c' k` with `c'` in the twisted centralizer of `δ` and
  `k ∈ linearLevel K n p`. It is the previous theorem after rewriting `chartTwist c`,
  `twistedNorm c` and `linearLevel` by the three identities above.

## Scope

The hypothesis is regularity of the twisted norm `δ θ(δ)` over the integers, not of `δ`; this
is the condition under which the coset condition at the norm is available. The module does not
compute twisted orbital integrals; the twisted coset condition is the input for evaluating the
twisted orbital integral of the characteristic function of `linearLevel` at such `δ`.

## Origin

The twisted coset condition rests, through
[`TwistedSubalgebraCoset`](../../TraceFormula/TwistedSubalgebraCoset.md) and
[`ModuleFiniteUnitNorm`](../../Algebra/ModuleFiniteUnitNorm.md), on integral units of an
unramified extension of local fields being norms of integral units: Serre, *Local Fields*,
Chapter V, §2, Proposition 3 and its Corollary, printed p. 82 (`serre-1979-local-fields`). The
specialization to the transported involution in the charts of an unramified chart, and the
identification of `chartTwist`, `twistedNorm` and `linearLevel` with the matrix-chart objects,
are derived here for the Library.
