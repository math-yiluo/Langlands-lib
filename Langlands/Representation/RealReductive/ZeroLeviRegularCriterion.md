# The discrete-series criterion from a nonzero regular model

`ParabolicPair.zeroLeviRegularCriterion` specializes the discrete-series
criterion to the situation arising in Langlands, §4, Lemma 4.10. Write
`M` for the zero Levi. Assume inner type and a nonzero smooth member of the
square-integrable model with a cofinite central annihilator and prescribed
left compact relations. Assume `DiscreteCoefficientCuspidalityStatement`
and `CuspidalRegularMomentStatement` on the norm-one group of `M`. The
conclusion is `DiscreteSeriesExistenceStatement` for `M` with any Borel
structure on its norm-one group. The measure hypotheses on the regular
model are those for `centralRegularAdmissibility` and
`rightRegularSquareIntegrability`.

The smooth function has nonzero image in the regular Hilbert space,
since equality almost everywhere of continuous functions for Haar measure
implies equality everywhere. In the admissible closed model, density gives
a nonzero compact-finite vector. `admissibleUnitaryFiniteVectorProjection`
provides an irreducible unitary summand. Separability permits transport
to the specified representation universe. Its embedding in the right
regular representation makes all its coefficients square-integrable.
The zero Levi equals its norm-one group under the canonical identification,
and the result is independent of the normalization of Haar measure. Its
split component is trivial. This proves existence directly.

For the converse implication in the criterion, `discreteSeriesSliceReduction`
transfers a discrete series to the norm-one group. There a diagonal inverse
coefficient of a nonzero compact-finite vector is a cusp form by the first
hypothesis. At the identity its value is the squared norm of the vector,
so the compact Cartan conclusion of the second hypothesis applies without
connectedness. The infinitesimal character assertion follows from
`discreteSeriesInfinitesimalCharacterReduction` and
`irreducibleAdmissibleCharacters`.
