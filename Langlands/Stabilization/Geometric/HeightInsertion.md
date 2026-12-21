# Finite products and the adelic height domain

Arthur defines the two height domains \(G_V^Z\) and \(G(\mathbb A)^Z\)
in *A stable trace formula I. General expansions*, §1, pp. 12–14.
For a global \(K\)-group we use the component convention of §4,
pp. 53 and 56. `HeightInsertionStatement` is a comparison derived from
these definitions in `Langlands.Stabilization.Geometric.HeightDomain`.

Fix a global component \(i\) and a finite set of places \(V\). Write
\(j\) for its tuple of local indices. The homomorphism
`GlobalKGroup.insertComponent` sends \(x\in G_V^j\) to an adelic point
\(\iota_{V,i}(x)\) of \(G_i\). At each \(v\in V\) it uses
`ComponentLocalization.toPlacePoints` to undo the chosen identification
of the local component with the base change of \(G_i\). It then uses
`AdelicGroupPoints.insertFiniteFactors` to put the identity outside \(V\).

The statement asserts injectivity of \(\iota_{V,i}\) and the equality of
homomorphisms
\[
   H_{G_i}\circ\iota_{V,i}=H_{V,i}.
\]
Here \(H_{G_i}\) is `characterLogHom` and \(H_{V,i}\) is `GlobalKGroup.height`,
the sum of the local logarithmic heights in multiplicative notation.
For any compact adelic subgroup \(K\) of \(G_i\), it also asserts
\[
   H_{G_i}(\iota_{V,i}(x) k)=H_{V,i}(x) \qquad (k\in K).
\]
This includes a compact level outside \(V\) acting by right multiplication.

For every common central torus \(Z\), `componentDomain V i` is the inverse
image of `adelicDomain i` under \(\iota_{V,i}\). When \(V\) contains all
archimedean places, the unique global lift of \(j\) is \(i\), and the
statement identifies `domain V j` with this same subgroup. When the image
of \(\mathfrak a_Z\) in \(\mathfrak a_{G_i}\) is zero, the inverse image
can be taken directly from `AdelicGroupPoints.normOneSubgroup`, the group
used for the ordinary norm-one tests in `Langlands.TraceFormula.Ordinary.NormOneTest`.
The comparison concerns the domains of functions. It leaves the analytic
conditions on test functions and choices of measures separate.
