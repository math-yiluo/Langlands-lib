# Trace class on the identity component of the zero group

`extendZeroGroupIdentityComponentTest` extends a test on the identity
component of `⁰G` by zero on `⁰G`, then extends it to `G` by split
covariance. The identity component is open and closed, so its extension
by zero is smooth and compactly supported on `⁰G`.

The measure on the zero group of the identity component pulls back Haar
measure along the two inclusions. `isHaarMeasure_zeroGroupIdentityComponentSlice`
uses the open identity-component inclusion and the identification of the
identity component with its entire zero group.

`integratedOperator_extendZeroGroupIdentityComponentTest` moves the
subrepresentation inclusion through the vectorwise integral. The
pullback measure and the zero extension identify the result with
integration of the extended test in the ambient representation.
`isTraceClass_integratedOperator_zeroGroupIdentityComponent` expresses the
subrepresentation operator as the orthogonal compression of that ambient
operator. The ambient regular character gives trace class, and compression
preserves it.
