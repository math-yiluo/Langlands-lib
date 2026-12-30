# The other maximal isotropic completion in split even dimension

Write \(r\) for the middle reflection in the matrix coordinates of
AGIKMS, Appendix A.3, and \(L\) for `cutLabel .sp c.finish`. The second
choice of maximal isotropic subspace exchanges the middle coordinates.
`otherSpecialPair_eq` and `otherFullPair_eq` identify the corresponding
parabolic pairs with the pairs for the grading
\(L\circ\texttt{epsilonPerm}\ m\ \texttt{true}\). The special case uses
`epsilon_specialFlag`. Passing to the ambient grading gives the full case.

## Transport of Levi subgroups

For an open realization and a compact representative inducing an
automorphism of the smaller group, `SmoothModel.OpenRealization.outerFullLevi`
pulls the whole conjugate Levi back to the original Levi. Ambient Levi
membership reduces this to `WeylLift.conj_mem_levi_iff`. The underlying map
on zero-Levi elements agrees with `outerLevi`, and compact elements stay
compact under conjugation.

`specialExchange` applies this construction to the inclusion of the
special orthogonal group, while `fullExchange` uses conjugation in the
full group. Composing the first charts with the inverse exchanges gives
`otherSpecialEquiv` and `otherFullEquiv`. Both are topological group
isomorphisms from the GL product indexed by `c.finish.ends`, with matrix
\[
               a\longmapsto r\,\texttt{wingMatrix}(c,a)\,r^{-1}.
\]
Compact elements project to unitary blocks by the compactness result for
the first charts.

## Parameters and scope

In `realProductParameter_transport` and `complexProductParameter_transport`,
composing a product chart with a topological group isomorphism has the
same effect on the parameter relation as pulling the representation back
by that isomorphism. Both assertions follow by unfolding restriction.
For each of the two new charts the compact projection result permits
`exists_realProductParameter` and `exists_complexProductParameter` to be
applied to an irreducible unitary tempered representation with the given
Haar measure on the zero group. The four existence theorems assume
`TemperedGLParameterStatement`.

As for `ArchimedeanWingLevi`, the full group chart describes the Levi
of the chosen completed flag. For \(c.\mathrm{last}<m\) this is the
inducing Levi of AGIKMS §§1.2 and 2.5. When \(c.\mathrm{last}=m\),
including \(m=0\), the chart gives its determinant-one part. The final
GL₁ describes split SO₂. The full inducing Levi in the stable case
adjoins the middle reflection and has residual O₂, as in the proof of
AGIKMS Lemma 1.7.1.
