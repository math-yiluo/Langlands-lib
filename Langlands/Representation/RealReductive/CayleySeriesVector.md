# A connected discrete series at a prescribed vector

`RealReductiveGroup.HasSeriesVector σ x` records an isometrically embedded
discrete series on the identity component with a parameter whose trace-dual
vector has ambient value $x$. This is the part of
`HasConnectedDiscreteSeriesParameter` used for the terminal chart in
`CayleyVectorDescent`, allowing the compact Cartan and the Haar measure in the
connected group to vary. The forward implication for a given compact Cartan
uses `corootVector_identityComponentCartanFormEquiv`.

Conversely assume the norm-one subgroup is the whole group, the identity
component has abelian compact centralizer at $x$, and the chosen compact
Cartan contains $x$. `HasSeriesVector.exists_connectedParameter` identifies
the Cartan of the witness with the transported Cartan by
`HasAbelianCompactCentralizer.cartan_eq` and pulls its form back by
`identityComponentCartanFormEquiv`. The same trace-dual comparison recovers
$x$. To use the prescribed component measure, `IsDiscreteSeriesOfParameter.changeHaar`
uses Haar proportionality for square-integrable coefficients and
`IsRegularCharacterFunction.of_isHaarMeasure` for the trace formula.

For a family of length one in a connected group of full real points,
`CorootFamily.hasCayleyDescent_one` uses this converse on the zero Levi.
The inverse Cayley transform leaves split dimension zero and hence gives a
compact Cartan. The family gives an abelian compact centralizer by
`hasAbelianCompactCentralizer_of_real_roots`, and this property descends to
the identity component of the zero Levi. The recovered parameter there
and the original parity eigenvector give `HasCayleyDescent.single` at $x$.
