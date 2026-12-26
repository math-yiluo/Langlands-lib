# From the unit trace identity to the coefficients

For `UnitTraceIdentity.coefficients_eq`, fix an infinitesimal character
\(\nu\) and a test with unit factors off \(V\), where \(V\) contains the
ramified places. Choose ordinary matches by `adelicPairTrace`. For each
\(c^V\), identify the discrete trace by the realization hypothesis and
the endoscopic trace by `adelicPairTrace` and `adelicDiscreteDecomposition`.
The unit trace identity equates these two values. Sum over \(c^V\) using
`adelicUnitSum` on both sides. This gives equality of `traceAt` at
\(\nu\) on unit tests for all sufficiently large \(V\). The fixed
infinitesimal character clause of `adelicTraceDetermination` identifies
the two infinitesimal parts. Evaluating at each index with its own
infinitesimal character gives equality of the coefficient functions.

Conversely, projecting equal coefficients and applying
`adelicDiscreteDecomposition` gives the spectral identity. Evaluating the
latter on any matching presentation gives the trace identity by
`adelicPairTrace`, including the spherical insertions. Restriction to
unit tests closes the cycle. Existence uses the unit case of that same
theorem and the assumed spherical lifts in the extra case.

For the summed trace, the endoscopic distribution equals the trace of
the transferred coefficients. With the multiplier input, equality on
all tests therefore implies equality of coefficients by the full
determination clause. The converse follows by applying the trace.

For the final two equivalences apply `adelicTraceReduction` with
`disc = S.trace d` and the spectral induction alternative. On every test
\(f\) with unit factors off \(V\) it gives that the full difference equals
the discrete difference, and that the discrete difference equals
\(S.\mathrm{trace}(d)(f)-B.\mathrm{distribution}(f)\). Every test has unit
factors off some sufficiently large finite set containing the ramified
places by `adelicUnitSum`. This proves the reverse passage from vanishing
of the differences to a global equality of functions. These are the equivalences of Mœglin–Waldspurger II,
X.5.9–X.5.11, using X.5.4 for determination.
