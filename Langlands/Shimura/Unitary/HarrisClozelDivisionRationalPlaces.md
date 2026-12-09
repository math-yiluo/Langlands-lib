# The Harris division group over the rational places

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionRationalPlaces` presents the adelic
points of the Harris division group over the places of `ℚ` instead of the places of the CM field.
Over the CM field `F`, the twist `x ↦ σ(x)⁻¹` of the division group is not a product of local
maps: at a place of the totally real field `E` that splits in `F`, it exchanges the components
at the two places of `F` above it. Over `ℚ`, the same twist is a product of local maps, one at
each place of `ℚ`. This is the form required by the Library's results on coset conditions
outside a finite set of places, such as `isTwistedCosetCondition_awayUnit` in
[`AdelicOrbitalSplit`](../../TraceFormula/AdelicOrbitalSplit.md), whose hypothesis `hloc` asks
for a local map `θloc i` at every place `i` with `atPlace i (Θ x) = θloc i (atPlace i x)`.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E F A n` a central simple unitary datum
([`CMData`](CMData.md)). `A` is also a `ℚ`-algebra, compatibly with `E` and `F`, and `𝔸_E` is a
`ℚ`-algebra. The division group `G_d = divisionGroup (E := F) (A := A)`
([`HarrisClozelGlobalJLStatement`](HarrisClozelGlobalJLStatement.md)) is the unit group scheme of
`A` over `F` attached to `Module.finBasis F A`. Its twist on the adelic points is
`divisionAdelicInvolution D`
([`HarrisClozelInvolutionStabilityStatement`](HarrisClozelInvolutionStabilityStatement.md)),
which in the coordinates `divisionAdelicTensorUnitsEquiv : G_d(𝔸_F) ≃* (𝔸_E ⊗_E A)ˣ`
([`HarrisClozelSignAdelicFibre`](HarrisClozelSignAdelicFibre.md)) is `x ↦ σ(x)⁻¹` for the scalar
extension `σ` of the involution of `D` to `𝔸_E ⊗_E A`.

The tensor algebras `𝔸_ℚ ⊗_ℚ A`, `𝔸_E ⊗_E A`, `𝔸_F ⊗_F A` and `ℚ_v ⊗_ℚ A`, for `ℚ_v` the
completion `placeCompletion ℚ v` of `ℚ` at a place `v`
([`AdelicGroupLocalPoints`](../../Global/AdelicGroupLocalPoints.md)), carry their module
topologies. These are local instances of the module: they do not affect other files.

## Results

### The rational group and the adelic comparison

- `divisionRationalGroup D` is `FiniteAlgebraUnits.groupScheme D.rationalBasis`
  ([`FiniteAlgebraUnits`](../../GroupScheme/FiniteAlgebraUnits.md)), the unit group scheme of `A`
  viewed as a `ℚ`-algebra, for the rational basis `D.rationalBasis` of `A`
  ([`RationalGroupScheme`](RationalGroupScheme.md)). Its points in a commutative `ℚ`-algebra `R`
  are the units of `R ⊗_ℚ A`. Below it is written `G_ℚ`.
- `divisionRationalAdelicUnits : (𝔸_ℚ ⊗_ℚ A)ˣ ≃ₜ* (𝔸_E ⊗_E A)ˣ` is the isomorphism of
  topological groups induced by `rationalTensorAdelesEquiv E A`
  ([`HarrisClozelUnitaryAdelicCoordinates`](HarrisClozelUnitaryAdelicCoordinates.md)) through
  `adelicTensorUnitsEquiv` ([`HarrisClozelAdelicTensorTopology`](HarrisClozelAdelicTensorTopology.md)).
  `divisionRationalAdelicUnits_val` states that its underlying element is the image under
  `rationalTensorAdelesEquiv E A`.
- `divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ₜ* G_ℚ(𝔸_ℚ)` is the isomorphism of topological
  groups composed of `FiniteAlgebraUnits.affinePointsContinuousEquiv` for `Module.finBasis F A`
  over `𝔸_F` ([`FiniteAlgebraUnitPointTopology`](../../GroupScheme/FiniteAlgebraUnitPointTopology.md)),
  the inverse of `adelicTensorUnitsEquiv` for `divisionTensorAdelesEquiv E F A`
  ([`DivisionAdelicInvolutionSemilinear`](DivisionAdelicInvolutionSemilinear.md)), the inverse of
  `divisionRationalAdelicUnits`, and the inverse of `affinePointsContinuousEquiv` for
  `D.rationalBasis` over `𝔸_ℚ`.
- `divisionRationalAdelicUnits_rcoord`: for `x : G_d(𝔸_F)`, the image under
  `divisionRationalAdelicUnits` of the coordinates `FiniteAlgebraUnits.affinePointsEquiv
  D.rationalBasis` of `divisionRationalAdelicEquiv D x` in `(𝔸_ℚ ⊗_ℚ A)ˣ` is
  `divisionAdelicTensorUnitsEquiv x`.

### The twist over the rational adeles

- `divisionRationalAdelicTwist D : G_ℚ(𝔸_ℚ) →* G_ℚ(𝔸_ℚ)` is, in the coordinates
  `(𝔸_ℚ ⊗_ℚ A)ˣ`, the map `y ↦ σ_ℚ(y)⁻¹`, where `σ_ℚ` is the scalar extension to `𝔸_ℚ ⊗_ℚ A` of the
  involution `D.rationalInvolution` of `A` over `ℚ` ([`CMData`](CMData.md)).
  `rcoord_divisionRationalAdelicTwist` states this formula.
- `continuous_divisionRationalAdelicTwist`: the twist is continuous.
- `divisionRationalAdelicUnits_inverseUnits`: `divisionRationalAdelicUnits` carries
  `y ↦ σ_ℚ(y)⁻¹` on `(𝔸_ℚ ⊗_ℚ A)ˣ` to `x ↦ σ(x)⁻¹` on `(𝔸_E ⊗_E A)ˣ`. This is
  `rationalTensorAdelesEquiv_baseChange` applied to inverses.
- `divisionRationalAdelicEquiv_involution`: for `x : G_d(𝔸_F)`,

  `divisionRationalAdelicEquiv D (divisionAdelicInvolution D x) =
  divisionRationalAdelicTwist D (divisionRationalAdelicEquiv D x)`.

  The proof compares coordinates in `(𝔸_E ⊗_E A)ˣ`, using `divisionRationalAdelicUnits_rcoord`
  on both sides, `divisionRationalAdelicUnits_inverseUnits` and
  `divisionAdelicTensorUnitsEquiv_involution`.

### The twist place by place

- `divisionRationalLocalTwist D v : G_ℚ(ℚ_v) →* G_ℚ(ℚ_v)`, for a place `v` of `ℚ` and
  `G_ℚ(ℚ_v) = PlaceGroupPoints ℚ G_ℚ v`, is, in the coordinates `(ℚ_v ⊗_ℚ A)ˣ`, the map
  `y ↦ σ_v(y)⁻¹`, with `σ_v` the scalar extension of `D.rationalInvolution` to `ℚ_v ⊗_ℚ A`.
  `affinePointsEquiv_divisionRationalLocalTwist` states this formula.
- `continuous_divisionRationalLocalTwist`: the local twist is continuous for the topology of
  `G_ℚ(ℚ_v)`. The proof transports continuity of `y ↦ σ_v(y)⁻¹` on `(ℚ_v ⊗_ℚ A)ˣ` through
  `affinePointsContinuousEquiv`; `σ_v` is continuous because it is `ℚ_v`-linear for the module
  topology.
- `affinePointsEquiv_atPlace`: the coordinates in `(ℚ_v ⊗_ℚ A)ˣ` of the component `atPlace ℚ G_ℚ v y`
  of `y : G_ℚ(𝔸_ℚ)` are the image of its coordinates in `(𝔸_ℚ ⊗_ℚ A)ˣ` under the projection
  `𝔸_ℚ → ℚ_v` (`adeleProjection ℚ v`), applied to the first tensor factor. This is
  `FiniteAlgebraUnits.affinePointsEquiv_naturality`.
- `atPlace_divisionRationalAdelicTwist`: for every place `v` of `ℚ` and `y : G_ℚ(𝔸_ℚ)`,

  `atPlace ℚ G_ℚ v (divisionRationalAdelicTwist D y) =
  divisionRationalLocalTwist D v (atPlace ℚ G_ℚ v y)`.

  The proof compares coordinates in `(ℚ_v ⊗_ℚ A)ˣ`: by `affinePointsEquiv_atPlace` both sides
  are images of the adelic coordinates under the projection, and the projection commutes with
  the scalar extensions of the involution (`AlgebraInvolution.changeCoefficients_involution`,
  [`Involution`](Involution.md)) and with inverses.

With `Θ = divisionRationalAdelicTwist D` and `θloc = divisionRationalLocalTwist D`, the theorem
`atPlace_divisionRationalAdelicTwist D i x` is the hypothesis `hloc x i` of
`isTwistedCosetCondition_awayUnit` and of `awayKernelTwist` in
[`AdelicOrbitalSplit`](../../TraceFormula/AdelicOrbitalSplit.md).

## Scope

The module identifies groups and twists; it does not compute orbital integrals and does not
identify `G_ℚ(ℚ_v)` with a product of groups over the places of `F` above `v`. The isomorphism
`divisionRationalAdelicEquiv` is built from adelic coordinates only. It is not shown to come from
an isomorphism of group schemes, for instance through `FiniteAlgebraUnits.weilRestrictionIso`
([`FiniteAlgebraUnitsWeilRestriction`](../../GroupScheme/FiniteAlgebraUnitsWeilRestriction.md)),
and it is not compared with rational points.

## Origin

Viewing the unit group of `A` over `F` as a group over `ℚ` is the Weil restriction
`Res_{F/ℚ}` of the unit group; on adelic points it corresponds to the identification
`𝔸_F ⊗_F A ≃ 𝔸_ℚ ⊗_ℚ A`, standard in the comparison of trace formulas for inner forms of
unitary groups and their base change. The module derives this identification and its
compatibility with the twist from the Library's coordinate isomorphisms
`divisionAdelicTensorUnitsEquiv`, `divisionTensorAdelesEquiv`, `rationalTensorAdelesEquiv`,
`adelicTensorUnitsEquiv` and `FiniteAlgebraUnits.affinePointsContinuousEquiv`. The local twists
and their compatibility with the projections to the places of `ℚ` are derived here for the
Library.
