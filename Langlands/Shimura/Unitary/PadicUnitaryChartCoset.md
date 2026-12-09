# The `p`-adic unitary coset condition in unramified charts

The module `Langlands.Shimura.Unitary.PadicUnitaryChartCoset` carries the unitary integral coset
condition of [`PadicUnitaryUnramifiedCoset`](PadicUnitaryUnramifiedCoset.md) from the matrix
model `M = ∏_{w | p} M_n(K_w)` to the local unitary group `G₀(ℚ_p)` of a central simple unitary
datum and its hyperspecial subgroup `unitaryLevel c`. In an unramified chart `c` the
transported involution preserves the integral order `∏_w M_n(O_w)`, so the stability hypothesis
of the earlier result holds automatically. The conclusion: at a rational prime `p` unramified in
`K`, for `y ∈ G₀(ℚ_p)` whose matrix coordinates are integral regular at every place above `p`,
every `x ∈ G₀(ℚ_p)` with `x⁻¹ y x ∈ unitaryLevel c` is `c' k` with `c'` in the centralizer of
`y` in `G₀(ℚ_p)` and `k ∈ unitaryLevel c`. This is one inclusion, the form of
`IsTwistedCosetCondition`, not an equality of sets.

## Setting

`E` is a totally real number field, `K` a totally complex quadratic extension of `E`, `A` a
`K`-algebra and `σ : SecondKindInvolution E K A`. For a prime `p` with `v = rationalPrimePlace p`
the place of `ℚ` at `p`, `M = MatrixProduct K v n` is `∏_{w | p} M_n(K_w)` over the places `w`
of `K` above `p`, and `O_w` the valuation ring of `K_w`. From
[`KottwitzChart`](KottwitzChart.md): `φ : PlaceCharts K A v n` is a family of charts
`K_w ⊗_K A ≅ M_n(K_w)`, `chartEquiv φ : ℚ_p ⊗_ℚ A ≃ M` the resulting ring isomorphism,
`transportedInvolution σ φ` the involution `σ ⊗ 1` carried to `M` along `chartEquiv φ`, and
`pointUnit φ` the matrix coordinates of a point of `G(ℚ_p)` as a unit of `M`. An unramified
chart `c : UnramifiedChart σ v n` consists of charts `c.charts` together with ring maps
`c_w : K_{w̄} → K_w` carrying `O_{w̄}` into `O_w`, such that
`transportedInvolution σ c.charts x` has `(k, l)` entry `c_w (x_{w̄} (rev l, rev k))` at `w`.
From [`PadicMatrixInvolution`](PadicMatrixInvolution.md) and
[`PadicMatrixCharts`](PadicMatrixCharts.md): `padicMatrixInvolution σ φ` is the `ℚ_p`-linear
involution `σ ⊗ 1` carried to `M` along the chart `padicMatrixChart φ` over Mathlib's `ℚ_[p]`,
and `integralMatrixOrder p K n` is the `ℤ_p`-order `∏_w M_n(O_w)`. From
[`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md): `integralMatrixUnits p K n` is the
group `∏_w GL_n(O_w)` of units `g` of `M` with `g` and `g⁻¹` in `∏_w M_n(O_w)`, and
`IsIntegralRegular g` says that at every `w | p` the matrices `g_w`, `g_w⁻¹` have entries in
`O_w` and the characteristic polynomial of `g_w` over `O_w` is separable. `IsUnramifiedAt v K`
says that every place of `K` above `p` has ramification index `1`.

For a group `G`, `IsTwistedCosetCondition (MonoidHom.id G) γ S` says that every `x ∈ G` with
`x⁻¹ γ x ∈ S` is `c k` with `c` in the centralizer of `γ` and `k ∈ S`
([`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md)).

## Transport along isomorphisms

- `Langlands.TraceFormula.isTwistedCosetCondition_of_mulEquiv e γ S T hST h`: let
  `e : G ≃* H` be a group isomorphism and `S ≤ G`, `T ≤ H` subgroups with `e x ∈ T ↔ x ∈ S` for
  all `x` (`hST`). If the coset condition holds in `H` for `e γ` and `T` (`h`), it holds in `G`
  for `γ` and `S`.

  Proof: for `x⁻¹ γ x ∈ S`, the element `e(x)⁻¹ e(γ) e(x) = e(x⁻¹ γ x)` lies in `T`, so
  `e x = c k` with `c` centralizing `e γ` and `k ∈ T`. Then `x = e⁻¹(c) e⁻¹(k)`, where
  `e⁻¹(c)` centralizes `γ` by injectivity of `e`, and `e⁻¹(k) ∈ S` by `hST`.

In the namespace `Langlands.Shimura.AlgebraInvolution`, for involutions `τ` of a `k`-algebra `B`
and `ρ` of a `k'`-algebra `N` (the base rings `k`, `k'` may differ) and a ring isomorphism
`e : B ≃+* N` with `ρ (e b) = e (τ b)` for all `b` (`he`):

- `map_mem_unitary_of_intertwining`: `e` maps unitary units of `B` to unitary units of `N`.
  Proof: `ρ(e x) = e(τ x) = e(x⁻¹)` for `x` unitary.
- `unitaryEquivOfIntertwining τ ρ e he : τ.unitary ≃* ρ.unitary`: the induced isomorphism of
  unitary groups, `x ↦ e x`, with inverse induced by `e⁻¹`, which intertwines `ρ` and `τ`.

## The involution in an unramified chart

All following declarations are in the namespace
`Langlands.Shimura.KottwitzUnramified.PadicCharts`.

- `padicMatrixInvolution_eq_transportedInvolution σ φ X`:
  `padicMatrixInvolution σ φ X = transportedInvolution σ φ X` for all `X ∈ M`. Both transport
  `σ ⊗ 1` on `ℚ_p ⊗_ℚ A`; they differ only in the identification of `ℚ_[p]` with the completion
  of `ℚ` at `v`. Proof: write `X = chartEquiv φ y`. At a place `w`, the first side is
  `φ_w` applied to the conjugation of `φ_{w̄}⁻¹(X_{w̄})` (`padicMatrixInvolution_apply_place`),
  and `φ_{w̄}⁻¹(X_{w̄})` is the `w̄`-component of `y`. The conjugation of the `w̄`-component of
  `y` is the `w`-component of `(σ ⊗ 1)(y)` (`placeTensorEquiv_involution` in
  [`KottwitzCompletionConjugation`](KottwitzCompletionConjugation.md)), which is the second
  side.
- `padicMatrixInvolution_mem_integralMatrixOrder σ c hX`: for an unramified chart `c`, the
  involution `padicMatrixInvolution σ c.charts` maps `∏_w M_n(O_w)` into itself. Proof: by the
  previous item and the field `involution_eq` of `c`, the `(k, l)` entry at `w` of the image of
  `X` is `c_w (X_{w̄} (rev l, rev k))`, which lies in `O_w` because `c_w` maps `O_{w̄}` into
  `O_w` (`conj_integer`).
- `integralUnitaryUnits σ φ`: the subgroup `U ∩ ∏_w GL_n(O_w)` of the unitary group
  `U = (padicMatrixInvolution σ φ).unitary`, the preimage of `integralMatrixUnits p K n` under
  the inclusion `U → Mˣ`.
- `isTwistedCosetCondition_padicUnitary_integral_of_unramifiedChart σ c hunr hγ`: let `c` be an
  unramified chart, `K` unramified at `p` (`hunr`) and `γ ∈ U` with `IsIntegralRegular γ`
  (`hγ`). Then every `x ∈ U` with `x⁻¹ γ x ∈ integralUnitaryUnits σ c.charts` is `c' k` with
  `c'` in the centralizer `U_γ` of `γ` in `U` and `k ∈ integralUnitaryUnits σ c.charts`. It is
  `isTwistedCosetCondition_padicUnitary_integral_of_isUnramifiedAt` of
  [`PadicUnitaryUnramifiedCoset`](PadicUnitaryUnramifiedCoset.md), with its stability
  hypothesis supplied by the previous theorem.

## The local unitary group

Here `D : CentralSimpleUnitaryData E K A n` is a central simple unitary datum with second-kind
involution `D.toSecondKindInvolution`, `G₀(ℚ_p)` is
`PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr v)`, the `ℚ_p`-points of its unitary
group scheme, and `c` is an unramified chart for `D.toSecondKindInvolution` at `v`. From
[`UnitaryLocalPoints`](UnitaryLocalPoints.md): `D.unitaryLocalPointsEquiv v` identifies
`G₀(ℚ_p)` with the unitary group of `σ ⊗ 1` on `ℚ_p ⊗_ℚ A`, and `D.unitaryLocalInclusion v`
embeds `G₀(ℚ_p)` in the similitude points `G(ℚ_p)`. From
[`UnitaryUnramifiedBaseChange`](UnitaryUnramifiedBaseChange.md): `unitaryLevel c` is the
subgroup of `x ∈ G₀(ℚ_p)` whose image in `G(ℚ_p)` lies in the level `c.level` of the chart,
that is, whose matrix coordinates and those of its inverse are integral.

- `unitaryChartEquiv D c : G₀(ℚ_p) ≃* (padicMatrixInvolution σ c.charts).unitary`, for
  `σ = D.toSecondKindInvolution`: the composite of `D.unitaryLocalPointsEquiv v` with
  `unitaryEquivOfIntertwining` for `chartEquiv c.charts`, which intertwines `σ ⊗ 1` with
  `padicMatrixInvolution σ c.charts` by `padicMatrixInvolution_eq_transportedInvolution` and
  the definition of `transportedInvolution`.
- `unitaryChartEquiv_val D c x`: the unit of `M` underlying `unitaryChartEquiv D c x` is
  `pointUnit c.charts (D.unitaryLocalInclusion v x)`, the matrix coordinates of `x`; this holds
  by definition.
- `mem_unitaryLevel_iff D c x`: `x ∈ unitaryLevel c` if and only if
  `unitaryChartEquiv D c x ∈ integralUnitaryUnits σ c.charts`. Both say that the matrix
  coordinates of `x` and of `x⁻¹` lie in `∏_w M_n(O_w)`.
- `isTwistedCosetCondition_unitaryLevel D c hunr hy` (main theorem): let `K` be unramified at
  `p` (`hunr`) and `y ∈ G₀(ℚ_p)` with `IsIntegralRegular (pointUnit c.charts
  (D.unitaryLocalInclusion v y))` (`hy`). Then every `x ∈ G₀(ℚ_p)` with
  `x⁻¹ y x ∈ unitaryLevel c` is `c' k` with `c'` in the centralizer of `y` in `G₀(ℚ_p)` and
  `k ∈ unitaryLevel c`. Proof: `isTwistedCosetCondition_of_mulEquiv` along `unitaryChartEquiv`,
  with `mem_unitaryLevel_iff` matching the subgroups and the chart theorem of the previous
  section in the target.

In the Lean source the place `v` is written out as `rationalPrimePlace p`, and the fields and
algebra of `D` are named `E'`, `K'`, `A'` (types in the lowest universe) to keep them apart from
the variables of the previous section.

## Scope

The coset conditions are one inclusion. The reverse inclusion holds when `y ∈ unitaryLevel c`
(for `x = c' k`, `x⁻¹ y x = k⁻¹ y k`), but it is not stated in the module. Integral regularity
of `y` is a hypothesis; the module does not discuss which elements of `G₀(ℚ_p)` satisfy it.
Ramified primes are not covered: `IsUnramifiedAt v K` is used through
[`PadicUnitaryUnramifiedCoset`](PadicUnitaryUnramifiedCoset.md).

## Origin

The integral coset condition for integral regular elements of an unramified unitary group
rests on integral units of unramified extensions of local fields being norms of integral
units: Serre, *Local Fields*, Chapter V, §2, Proposition 3 and its Corollary,
printed p. 82 (`serre-1979-local-fields`), the input of
[`UnitarySubalgebraCoset`](../../TraceFormula/UnitarySubalgebraCoset.md). The transport to
`G₀(ℚ_p)` through the charts of an unramified chart is derived here for the Library.
