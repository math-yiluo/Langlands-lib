# Exterior algebra factorization along a stable splitting

Let \(i:V\to W\) be an injective linear map over a field \(F\) and
let \(U\) be a complement to its image, with inclusion \(j:U\to W\).
`Langlands.Algebra.ExteriorFactorizationStatement` states that the map
\[
 e:\Lambda V\otimes_F\Lambda U\longrightarrow\Lambda W,\qquad
 a\otimes b\longmapsto (\Lambda i)(a)\,(\Lambda j)(b)
\]
is a linear isomorphism. Multiplication on the first factor gives the
left \(\Lambda V\)-action, and \(e\) intertwines it with multiplication
through \(\Lambda i\). For each \(n\), the span of the tensors of bidegrees
\((p,q)\) with \(p+q=n\) maps onto \(\bigwedge^n W\).

The same \(e\) works for all pairs of endomorphisms \(\sigma\) of \(V\)
and \(\tau\) of \(W\) such that \(\tau i=i\sigma\) and \(\tau(U)\subset U\).
It intertwines \(\Lambda\sigma\otimes\Lambda(\tau|_U)\) with \(\Lambda\tau\).
In particular this gives equivariance by applying the identity to each
group element, including when the action on \(V\) is trivial.

This is the exterior algebra step in the proof of Proposition 7.7.4 of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 130,
following Lemma 7.7.5. There \(V\) is the special abelian Tate space,
\(W\) the generic abelian Tate space and \(U\) a Galois-stable complement.
Exterior degree \(n\) corresponds to cohomological degree \(-n\). The
statement isolates the linear algebra and assumes the splitting. It
makes no assertion about intermediate extension or stalks.
