# The Witt trace Casimir in the actual Harris Lie algebra

The distinguished place of the Harris similitude group has a Witt basis for signature
\((r+1,1)\). The map `harrisActualWittLie` places a matrix from this basis in the
distinguished real-place factor of the complex matrix model and applies the inverse
complex Lie chart. The associated enveloping map `harrisActualWittEnveloping`
carries the trace Casimir to `harrisActualWittCasimir` in the centre of the actual
enveloping algebra. Its centrality comes from `harrisWittCasimir` and the
enveloping algebra equivalence.

The scalar formula follows from `rankOneMatrixCasimirProjection` via
`rankOneMatrixCasimirEvaluation`. The Lean proof composes the lift of the given
Lie action with the Witt enveloping map. On Lie generators this composite agrees
with the action pulled back along `harrisActualWittLie`. A nonzero linear
evaluation that kills the positive directions and has the prescribed split and
Levi eigenvalues therefore evaluates the Casimir by
\(\frac12(h+it)^2-(r+1)(h+it)+\mathrm{levi}\).
If the Casimir acts by a scalar, that scalar equals this polynomial at \(t\).
Its degree is two, so each fixed scalar cuts out a finite set of real parameters.
This is the scalar comparison on the differentiated finite-vector spaces used
in the Harris basic trace expansion.
