# Sign data at rational points of a regular twisted norm fibre

`DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx` (module `HarrisClozelCanonicalFibreSign`) collects, for a point `x` of the regular twisted norm fibre of `δ` in the norm-one Harris division group, what the sign comparison at the complex place `v` of `F` uses. These are regularity, measures and a trace density for the component of `x` at `v` read in `GL_n(ℂ)` through a chart `e`, adelic quotient measures, and integrability of the orbit functions at `x` and at its sign translate. `divisionFibreSignData_of_isClosed` (module `HarrisClozelFibreSignDataExistence`) reduces the adelic part to closedness of the adelic twisted orbits of `x` and of its sign translate. This module proves that closedness when `x` is rational and its local twisted norm at `v` is regular. Only the data at `v` then remain as hypotheses. The argument is derived and is not in Clozel's text. The division statements take `D : CentralSimpleUnitaryData E F A n`, whose definition requires `1 < n`.

Notation: `Gd` is the Harris division group, `AG` its adelic points, `Nd` the norm-one subgroup, `θ` and `θc` Clozel's involution on `AG` as a homomorphism and as a continuous automorphism. `TwistedOrbit θ r` is the set of `twistedConj θ y r = y⁻¹ * r * θ y`. `divisionPlaceTwistedOrbit D v y` (module `HarrisClozelSignTranslateClosedOrbit`) is the local twisted orbit at `v` of the component of `y` at `v`, for the local involution `divisionRealPlaceInvolution D v`. `complexTwistedOrbit τ g` (module `HarrisClozelRegularTwistedOrbitClosed`) is the twisted orbit `{y⁻¹ g τ(y)⁻¹}` in `ComplexGroup n = GL_n(ℂ)`. For `z : AG`, `loc z` is `e` applied to the component of `z` at `v`.

## Charts at a complex place

Here `v` is an infinite place of `F`, `e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n` and `τ : AlgebraInvolution ℝ (MatrixAlgebra n)`.

- `IsDivisionPlaceChart D v e τ` (definition): `e (divisionRealPlaceInvolution D v a) = τ.inverseUnits (e a)` for every `a` in the points at `v`, so `e` carries the local involution to `y ↦ τ(y)⁻¹`.
- `divisionPlaceTwistedOrbit_eq_preimage D he y`: for such a chart, `divisionPlaceTwistedOrbit D v y = e ⁻¹' complexTwistedOrbit τ (loc y)`, because `e` carries twisted conjugation by `a` to twisted conjugation by `e a`.
- `isClosed_divisionPlaceTwistedOrbit_of_isRegular D he y hr`: if the twisted norm `τ.twistedNorm (loc y)` has a separable characteristic polynomial, then `divisionPlaceTwistedOrbit D v y` is closed. This combines the preimage description with `isClosed_twistedOrbit_of_isRegular` and the continuity of `e`.
- `twistedNorm_divisionPlaceChart D he y`: `τ.twistedNorm (loc y) = loc (y * θ y)`. The proof uses `atPlace_divisionAdelicInvolution_real`, by which the projection to `v` intertwines `θ` with the local involution.

## Rational points of the fibre

Here `δ : Aˣ` has regular twisted norm, `w` is an infinite place of the regular norm fixed field of `δ`, `hv` says that `v` lies above the restriction of `w` to `E`, and `x : Nd` lies in the twisted norm fibre of `δ` (`hx`). The sign translate of `x` is `divisionRegularNormSignUnit D δ w * x`.

- `twistedNorm_divisionPlaceChart_signTranslate D δ w he x hx`: the sign translate of `x` and `x` have the same local twisted norm at `v` through the chart. This follows from `divisionRegularNormSignUnit_mul_fullTwistedNorm`, by which they have the same adelic twisted norm `y θ(y)`.
- `isClosed_divisionTwistedOrbit_signTranslate_of_isRegular D δ w he hdiv hG hv hxr hx hr`: under `hdiv : D.IsDivision` and `hG : IsConnectedReductive Gd`, if `x` lies in `rationalNormOneSubgroup F Gd` and `τ.twistedNorm (loc x)` is regular, then the adelic twisted orbit of the sign translate of `x` is closed. The local orbit at `v` of the sign translate is closed by the previous two results, and `isClosed_divisionTwistedOrbit_signTranslate_of_rational` gives the adelic closedness.
- `divisionFibreSignData_of_rational D δ w he hdiv hG hv μreal f μC x hxr hx hr hreal`: for a regular right-invariant Haar measure `μC` on the fibre centralizer of `δ` and a rational `x` as above, `DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx` holds. Its hypotheses are `hr` and `hreal`, the data at `v`: a right-invariant Haar measure on the twisted centralizer of `loc x` in `GL_n(ℂ)` with a quotient measure compatible with `μreal` and a trace density. The adelic twisted orbit of `x` is closed by `isClosed_divisionTwistedOrbit_of_rational`.

## Scope

The data at `v` in `hr` and `hreal`, and the chart `e` with `IsDivisionPlaceChart D v e τ`, are hypotheses here. The results apply to rational points of the fibre only.
