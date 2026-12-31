# Lifting a simple member from orbital and character identities

`simpleJoint` proves `SimpleJointStatement` under the hypotheses of
`SimpleJoint`, including the results in `SimpleJointLemmas`. For the
joint infinite block let \(T\) be the transferred rows and \(S\) the
stable rows on the target test space \(Y\). Forward matching lets us
regard \(T\) as a map into the range of \(S\). Composing with the inverse of
\[
 Y/\ker S\;\xrightarrow{\ \sim\ }\;\operatorname{im} S
\]
gives a linear transfer into the stable quotient. For every matched
pair \(Tf=Sg\) the image of \(f\) is exactly \([g]\). Consequently the
normalized identity on matched pairs gives the spectral identity for
this linear transfer. The forward equivalence followed by inclusion
reads both sets of orbital rows.

On ordinary spectral points put \(p\sim q\) if \(q=\rho(w)p\) for a
Weyl element \(w\). The action on transforms reads the value at
\(\rho(w^{-1})p\), which lies in the same orbit as \(p\). Pulling this
relation back along the map of selected points gives the target
equivalence and immediately proves reflection. Preservation of the
selected charts gives saturation.

For related target points, covariance compares stable rows after
precomposition by a map \(a\). Each \(a(x)\) can be reached from \(x\)
by a finite sequence of single-place automorphisms. A slice at fixed
finite coordinate is invariant under one such step by the symmetry of
the adelic representative. This passes to the span of the slices and
then to every finite sequence of steps. Thus \(g\circ a=g\) for every
target slice test \(g\), even when the sequence depends on \(x\).
Covariance with the same test on both sides gives the required
invariance of its stable rows.

`HeckeInfiniteTypesStatement` identifies the source slice space with
the tests bounded by finitely many compact types and gives such a bound
for each target slice test. Both maps preserve the underlying functions,
so the orbital rows on slices agree with the rows factored through the
quotient. This completes `TraceComparison`. The first conclusion of
`SimpleTraceStatement` gives the joint model on the actual orbital pair.
`SimpleSectionsStatement` now applies with the given finite-place data
to give lifting, a linear section, surjectivity and the embedding
conclusion.
