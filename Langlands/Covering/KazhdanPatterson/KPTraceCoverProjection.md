# Trace class on the quotient by split scalars

Write $G$ for the adelic cover, $q:G\to M$ for its quotient by the lifted
split centre and $\delta$ for the determinant norm after projection. Use the
Borel measurable space on $\mathbb R_{>0}$, represented by `ℝ≥0ˣ`.
`kpTraceIsSplitAverage D α k f` means that for some homomorphism $j$ onto
the lifted split centre with $\delta(j(t))=t$, one has

$$ f(q(g))=\int k(j(t)g)\,d\alpha(t) $$

for every $g$. Here $\alpha$ is a Haar measure in the trace-class results.

For a continuous compactly supported $k$, `kpTraceIsSplitAverage.traceClass`
passes trace class from its integrated action on the automorphic Hilbert
space to the cut operator associated to $f$. The decomposition comes from
`exists_kpTraceSplitEquiv` applied to $(\delta,q)$. The right action descends
through $q$, so `continuous_kpL2RightAction_orbit` and the quotient topology
give continuity of the descended orbits. `kpTraceSplitAverage_apply`
identifies $f$ with the average in the product coordinates. The result
follows by `RealizesCut.traceClass_of_split`.

`kpTraceIsSplitAverage.supercuspProduct` applies this argument to the span
of smooth convolution products whose right factors have a supercusp factor
at one fixed finite place. The comparison of local covers is a group
isomorphism and homeomorphism preserving projection. Smooth convolution
preserves the test function conditions by `isCoverTestFunction_convolutionIntegral`.
Continuity and compact support extend by span induction. The full operator
is trace class by `kpTraceSupercuspProduct_traceClass`, for a nonzero finite
invariant automorphic measure. The resulting cut operator has image in the
discrete part by `kpSplitCentreQuotientAction.discrete_range`, and its
operator trace realizes `kpTraceOperatorTrace` by the last clause of
`RealizesCut`. These conclusions assume the split average identity and a
realization of the cut operator.
