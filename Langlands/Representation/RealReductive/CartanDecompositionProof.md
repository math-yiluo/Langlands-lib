# Proof of the Cartan decomposition

`Langlands.RealReductive.cartanDecomposition.{u,v}` proves the published
`CartanDecompositionStatement.{u,v}`. For a linear real reductive group \(G\),
it realizes \((k,X)\mapsto k\exp X\) as both a homeomorphism and a smooth
diffeomorphism. The factors are the Cartan fixed subgroup \(K\) and the
\((-1)\)-eigenspace \(\mathfrak p\) of the Lie algebra Cartan involution.
The result uses the exponential charts on \(G\) and \(K\) and the vector space
charts on \(\mathfrak p\). [Cartan decomposition statement](CartanDecomposition.md)

The inverse sends \(g\) to
\[
\left(g\exp(X(g))^{-1},\,X(g)\right),
\qquad X(g)=\tfrac12\operatorname{logGram}(g).
\]
The logarithm of \(g^\dagger g\) belongs to the Lie algebra of \(G\) and is
fixed by the ambient involution \(\dagger\), so \(X(g)\) lies in
\(\mathfrak p\). Set \(a=\exp X(g)\). In the ambient units,
\(a^\dagger=a\) and \(a^2=g^\dagger g\), hence
\((ga^{-1})^\dagger(ga^{-1})=1\), which puts \(ga^{-1}\) in \(K\).
Conversely, for \(g=k\exp X\) with \(k\in K\) and \(X\in\mathfrak p\),
one has \(g^\dagger g=\exp(2X)\). Uniqueness of the logarithm among
\(\dagger\)-fixed exponents gives \(X(g)=X\), so the first factor recovers
\(k\). [Construction of the logarithm](CartanPolar.md)

The exponential charts on the images of \(G\) and \(K\) in the ambient units
give smooth inclusions into the ambient algebra. In those charts, smoothness
of a map into either group follows from smoothness of its ambient value.
The proof transports these facts along the homeomorphisms from the groups
onto their images, using the specified transported charts. The forward
ambient map is smooth by smoothness of multiplication and the exponential.

For the inverse, at each \(g\) the ambient logarithm has a smooth local
extension. Composing with continuous linear projections onto the Lie
algebra and then onto \(\mathfrak p\), and multiplying by \(\tfrac12\),
gives a smooth local representative of \(X\). The ambient value of the
first factor is the product of the inclusion of \(g\) and \(\exp(-X(g))\),
so the chart criterion gives smoothness into \(K\). The two factors form
the smooth inverse. The underlying homeomorphism of this diffeomorphism
uses the original subgroup and subspace topologies.

The Cartan map and inverse follow Wallach, *Real Reductive Groups I*
(Academic Press, 1988), Lemma 2.1.5, printed p. 44. The smooth
diffeomorphism is the assertion of Theorem 2.1.8(1), printed p. 46, for
the exponential charts in the statement.
