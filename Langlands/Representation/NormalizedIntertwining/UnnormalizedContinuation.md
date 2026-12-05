# Continuation of the compact intertwining operators

The point identification of the Levi transports the unramified character
space and the open decay region to the Levi scheme.
`exists_parameterMap_mem_decayRegion` shows that this region meets the
block parameter family. The construction uses a strictly descending real
progression of block parameters with spacing larger than the cone bound.

`schemeContinuationData` applies `compactInductionContinuationData` to
the full-source integrals on this open region, using the transported
rationality statement. It gives a regular denominator, nonzero on the
decay region, and a global polynomial family on the fixed compact pictures.
The cleared intertwining relation holds at every scheme character, so the
compact equivalences lift the numerator to an actual intertwining map
`schemeNumerator` at every character. `schemeNumerator_restriction` identifies
its restrictions with the polynomial family. On the decay region,
`schemeNumerator_eq_smul` identifies it with the denominator times the integral.
