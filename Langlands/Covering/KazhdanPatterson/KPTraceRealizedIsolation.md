# Isolating an ordinary cuspidal class by matching spherical words

This is a derived step in the trace comparison. `linearClassWeight A` uses
`kpLinearTraceWeight` with the constant label zero, evaluated at zero.
At the class of a `KPLinearIndex` it therefore returns the trace of the
compression of `A` to the corresponding closed cuspidal realization.

`RealizesTensor.isolate` assumes the regularity of the two tensors,
scaled units away from a finite set, and `MatchingFactors` for every
ordered word of standard spherical tests and their adjoints outside the
chosen finite places. The finite set of exceptions for the original
units avoids those word coordinates. Given the measure normalizations,
central cutoffs and an orthogonal irreducible decomposition of the
discrete part, the theorem constructs the two integrated operators.
For an ordinary index spherical outside the chosen places, the cover
compression traces sum to the ordinary class weight. The sum runs over
the fixed central character within the corresponding Satake fibre.

The proof identifies the embeddings of the twisted local covers with
the adelic coordinate embeddings using `traceLocalEquiv_embedding` and
obtains continuity from `traceLocalHomeomorph`. It then applies
`exists_wordOperators`, using `kpUnitHeckeUnrestricted` for the tame
unit transfer. The empty word supplies the tensor factor hypotheses.
`kpTraceLinearOperator.fixed` and `TameOutside.fixed` give invariance
of the images at the required places. The trace ideal property gives
trace class on the cuspidal subspace. Finally `tensorCentralIsolation`
uses the word identities with constant label zero and multiplier one.
This argument assumes local matching for the inserted words.
