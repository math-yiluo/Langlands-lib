# Comparing tensor traces and recovering a finite star identity

`KPSectionTensorTrace` combines the analytic and tail conditions on the full tensors, matching on every split slice at infinity, and the joint geometric expansion for the split averages with trace values $l,b$. The following deductions assume a totally complex number field and use Haar measure $\alpha$ on the positive split group. Write $d$ for `kpSectionSplitScale` with respect to this measure and exponent $n$.

## Global comparison

If every finite factor pair satisfies `kpTraceFiniteMatch`, `kpSectionTensorTrace_compare` gives $l=(nd)b$. The proof uses `kpTraceStarFamily_of_elliptic` for each rational root with regular elliptic power. This supplies a restricted representative of the rational lift with the required finite stars and trivial signs at all complex places. Finite components of the split translations are trivial, so `kpTraceFiniteMatch.to_place` yields the finite slice identities. Those at infinity hold by hypothesis. `kpSectionTensorRelation_of_match` proves the averaged orbital relation, and `KPSectionOperatorExpansion.compare` sums over power classes.

## Recovery at a chosen finite place

Suppose all other finite factors match and $l=(nd)b$. Assume the power class of $x$ is isolated in the sense of `KPSectionIsolatedPair`, with $x^n$ regular elliptic, and that a calibration at the chosen place exists for some geometric measure system at $x$. Then `kpSectionTensorTrace_extract` gives `HasKPSectionMatchedMeasure` in twisted local coordinates at the image of $x$.

The isolation result for the operator expansion gives the averaged orbital relation at $x$. With the same reciprocal star construction, all slice identities away from the chosen place are available. `kpSectionTensorRelation_extract` recovers the missing equality for one nonzero regular right-invariant quotient measure. Conjugation through the finite covering equivalence carries the resulting integral to the twisted star and preserves the underlying quotient measure.
