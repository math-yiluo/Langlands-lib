# From a completed node to an affine chart

Let \(A\) be a Noetherian local \(k\)-algebra with maximal ideal
\(\mathfrak m\), and suppose its completion at \(\mathfrak m\) is
isomorphic over \(k\) to \(k[[u,v]]/(uv)\). This is the completed-local-ring
criterion for a split node. [Stacks Project, Lemma 53.19.11](https://stacks.math.columbia.edu/tag/0CBW)

`nodeQuotientPowEquivOfCompletion` composes the quotient comparisons for
completion, the given isomorphism of local rings, and the truncations of the
polynomial node \(k[u,v]/(uv)\). The result identifies the quotients of
\(A\) by the powers of \(\mathfrak m\) with those of the polynomial node by
the powers of \((u,v)\), compatibly with reduction. At order one, taking
the constant coefficient identifies the residue field of \(A\) with \(k\).

`exists_nodeChart_of_completion` lifts the two polynomial variables from
the quotient modulo \(\mathfrak m^3\). Compatibility with the lower
quotients places the lifts \(a,b\) in \(\mathfrak m\). Nakayama's lemma
shows that they generate \(\mathfrak m\), and it lifts the containment of
\(\mathfrak m^2\) in \((a+b)\mathfrak m\) from the quotient. The relation
\(uv=0\) gives \(ab\in\mathfrak m^3=(a+b)^2\mathfrak m\). Comparing the
linear coefficients at the polynomial node proves that the classes of
\(a,b\) are independent in \(\mathfrak m/\mathfrak m^2\).

`Langlands.RingTheory.IsNodeChart.exists_away_nodeChart` applies when
\(A\) is the localization of a Noetherian ring \(B\) at a maximal ideal.
A common denominator gives representatives of both chart generators in
\(B\). The relations are invariant under the resulting simultaneous unit
scaling. Finite generation of the ideals allows the containments to be
cleared by one more denominator. On the principal open where this
denominator is invertible, the extended ideal remains maximal and the
relations hold. Independence is checked by mapping back to \(A\).
