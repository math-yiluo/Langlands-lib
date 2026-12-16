# Regular connected parameters on a full norm-one group

Let \(R\) realize a real reductive group \(G\) whose norm-one subgroup is
all of \(G\). Fix a compact Cartan subalgebra \(\mathfrak t\) and a Haar
measure \(\mu\) of the norm-one group.

`HasConnectedDiscreteSeriesParameter` means that the restriction of a given
Hilbert representation to \(G^\circ\) contains an isometrically embedded
discrete series with the specified parameter. The parameter is a form on
\(\mathfrak t\), carried to the identity component by
`identityComponentCartanFormEquiv`. The character formula there uses
`componentSliceMeasure` for \(\mu\). The two Hilbert spaces are in the same
universe.

`exists_connectedDiscreteSeriesParameter` proves existence for every
irreducible discrete series on \(G\). Such a parameter is regular by
`isRegularParameter_of_connectedDiscreteSeriesParameter`, which transfers
regularity through the Cartan identification.

## Proof

First, in a connected group, `exists_discreteSeriesParameter_fullSlice`
applies the exhaustion part of `discreteSeriesParametrization`. The full
slice equivalence transports the Cartan, the representation and the Haar
measure to the norm-one realization. Transport back by
`isDiscreteSeriesOfParameter_toUnitsEquiv` recovers the original
representation and measure. Both Lie algebra maps preserve the ambient
vectors, so the resulting Cartan is the one prescribed at the outset.

For a possibly disconnected group, uniqueness of Haar measure up to a
positive scalar transfers the discrete series condition to the specified
measure. `discreteSeriesHilbertCoefficients` gives square integrability of
all Hilbert coefficients after identifying the full slice with the group.
`finiteIndexSquareIntegrableRestriction` gives a closed irreducible subspace
on the open identity component with square-integrable coefficients. Its
inclusion is the required isometry. The compact Cartan makes the split Lie
algebra trivial, so the identity component also has full norm-one subgroup.
Apply the Hilbert coefficient criterion there in reverse and use the
connected exhaustion result on the transported Cartan.
