# Hilbert space evaluation for a subgroup type

Let \(K\) be a subgroup of \(G\), and let \(j\colon A\to G\) be a group
homomorphism whose image commutes with \(K\). Assume \(G=j(A)K\).
Let \(\pi\) be a topologically irreducible representation on a complex
Hilbert space \(E\) that is unitary on \(K\). For a unitary irreducible
matrix representation \(\tau\) of \(K\) of dimension \(d\), write \(P\)
for `multiplicitySpace π K τ`. This space consists of the \(d\)-tuples
of vectors in \(E\) obtained by evaluating \(K\)-intertwiners on the
standard basis. The \(A\)-action on \(P\) is given by `multiplicityAction`.

If \(P\) is nonzero, `isotypicHilbertEvaluation` proves
`IsotypicHilbertEvaluationStatement`. There is a complex-linear isometric
isomorphism \(e\colon P^{\oplus d}\to E\) for which \(\pi(j(a)k)\) acts on
\(P^{\oplus d}\) by

\[
  (x_\ell)_\ell \longmapsto
  \left(\sum_{\ell=1}^d \tau(k)_{i\ell}\,a x_\ell\right)_{i=1}^d .
\]

The proof uses the coordinate inner-product identity
`natCast_mul_inner_apply` in `IsotypicMultiplicitySpace`. Summing the
matching coordinates of a tuple in \(P^{\oplus d}\) gives a linear map
whose inner products are \(1/d\) times the Hilbert sum inner products.
The map scaled by \(\sqrt d\) is an isometry and therefore has closed
range. The defining coordinate identities of \(P\) show that it
intertwines the displayed action with \(\pi\). Its range is invariant
under \(G\), and \(P\ne 0\) gives a nonzero vector in the range by
injectivity. Topological irreducibility then makes the map surjective.
