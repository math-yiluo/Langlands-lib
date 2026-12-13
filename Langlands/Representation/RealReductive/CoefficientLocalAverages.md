# Local integral bounds for compact-bifinite functions

Let the group be of inner type and fix a minimal parabolic pair. For a smooth
centre-finite, compact-bifinite function \(f\), `exists_coefficient_localIntegral_bound`
gives a constant \(B\ge 0\) for each compact neighborhood \(C\) of the identity
in the zero group with Haar measure \(\mu\), such that for every \(g\in G\)
\[
  |f(g)| \le B\int_C |f(gx)|\,d\mu(x).
\]
The same conclusion holds with \(xg\) and a possibly different constant.
`localTranslatePoint` encodes both choices, with `true` for \(gx\).

This estimate follows from the finite-dimensionality argument in
`CompactTranslateRelations` and the pointwise limit argument in `LocalIntegralBound`.
First take arbitrarily small compact neighborhoods of the identity invariant
under conjugation by the maximal compact subgroup. Such neighborhoods exist
by the tube lemma applied to conjugation along the compact subgroup times
the identity, followed by taking all the compact conjugates of a smaller
compact neighborhood. Haar measure on the zero group is invariant on both
sides. A change of variables by conjugation therefore makes the integral
operator over each such neighborhood commute with both compact translations.

The operator acts on smooth functions on the full group. The integration
parameter ranges over the compact neighborhood with its induced measure.
`smoothScalarCompactIntegral_enveloping` moves the central differential
operator under the integral, where `smoothCentralBitranslation` shows that
each integrand satisfies the original homogeneous central equations. Thus
these local integrals all belong to one finite-dimensional space of functions
on the full group. Applying `exists_localIntegral_bound` gives the estimate
on the specified neighborhood, which need not be invariant under conjugation.
