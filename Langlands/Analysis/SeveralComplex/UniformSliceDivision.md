# Division by a holomorphic denominator with uniform bounds

Let \(d\) be holomorphic on an open neighbourhood \(U\) of \(s_0\) in a
finite-dimensional complex normed space, with nonzero germ at \(s_0\).
Let \(N(s,x)\) be holomorphic in \(s\) on \(U\) for each index \(x\). If
each \(x\) admits a bound \(\lVert N(s,x)\rVert\le M_x\lVert d(s)\rVert\)
near \(s_0\), `exists_uniform_division` gives one open neighbourhood
\(V\subseteq U\) of \(s_0\) and a family \(H\) holomorphic in \(s\) on \(V\)
with \(dH=N\). A bound for \(N\) on \(U\) uniform over any set of indices
gives a bound for \(H\) on \(V\) uniform over those indices.

The proof applies Cauchy's formula and the removable singularity theorem
on parallel complex lines. The nonzero germ gives a direction in which
the restriction of \(d\) to the line through \(s_0\) has at most an isolated
zero there. Compactness gives a circle in each nearby line on which the
denominator is bounded away from zero, using a fixed radius and shrinking
the set of centres. These circles define \(H\) using `circleDivision` from
`HolomorphicSliceDivision`. For each \(x\) separately, the zeros inside a
circle lie close enough to the centre that the given bound removes the
singularities. The Cauchy formula proves the division identity near
\(s_0\) for this \(x\). The identity theorem extends the equality to all of
the common ball. The lower bound for \(\lVert d\rVert\) on the circles
then gives the claimed bounds directly from the circle averages.

`exists_uniform_extension_of_division` applies this result to a quotient
\(Q\) given on \(U\cap D\) for a dense open set \(D\). It takes pointwise
bounds for \(Q\) near \(s_0\) along \(D\). By continuity, the resulting
inequalities between \(\lVert N\rVert\) and \(\lVert d\rVert\) extend to
open neighbourhoods of \(s_0\). Cancellation gives equality with \(H\)
on \(V\cap D\) where \(d\ne 0\), and continuity extends this equality
throughout \(V\cap D\). This is a local consequence of the identity
theorem and complex division on discs.
