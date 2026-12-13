# Detecting the covered component by ordinary auxiliary tests

`HasKPAuxiliaryTraceMatrix` describes the weights supplied by a family
of ordinary pseudo-coefficients in a fixed central character. Entry
$(t,i)$ is the trace of the test for $t$ on the ordinary representation
indexed by $i$. The matrix is symmetric with entries zero or one and
diagonal one. A nonzero entry implies equivalence of the two covered
representations. The definition records the realizing tests, including
their nonelliptic orbital vanishing.

## Existence at a finite place

`IsKPOrdinaryEllipticFamily.exists_traceMatrix` applies the
[pseudo-coefficient construction](KPFixedCentrePseudoTests.md) to a
family of ordinary discrete series in one central character for which
ordinary equivalence implies covered equivalence. A nonzero trace forces
ordinary equivalence by the indicator identity.

`KPTraceCoverData.exists_auxiliaryTraceMatrix` assumes good regular
support and specializes this result to a finite place of the adelic
cover. The family consists of character lifts with the restriction of
one unitary adelic central character, and the ordinary representations
are essentially square-integrable. The symbol law and the local Hilbert
pairing give the inputs of the [fixed-sector result](KPFixedCentreOrdinary.md).
The restricted character is unitary because the local centre maps to the
adelic centre. This gives both ordinary square integrability and detection
of the covered type.

## The two-place selection

The use in the argument of Flicker and Kazhdan, *Metaplectic correspondence*
(1986), §28, p. 105, is conditional on a weighted product identity.
`HasKPAuxiliaryTypeComparison.of_traceMatrices` takes the source index
`none` and the spectral indices `some i`. At the first place use the
matrix above. At the second it suffices to have a symmetric matrix of
zeros and ones with diagonal one. The entrywise product separates every
missed index. A nonzero product in the source row requires a nonzero
first factor, hence equivalence to the first covered source component.
This gives the [auxiliary type comparison](KPFixedCentreWeights.md).
The result does not construct matching covered functions or establish
the weighted identity.
