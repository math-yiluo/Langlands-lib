# Smooth representatives in normalized induction

The module
`Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement`
states the comparison between the smooth covariant functions on \(G\) and
the smooth \(K\)-finite vectors of the normalized Hilbert induction.
The inducing representation is a Hilbert representation of the zero Levi.

The statement gives a complex-linear map from the Harish-Chandra space of
the completed representation to `normalizedInductionSmooth`. For each
vector \(a\), the map gives a covariant function \(F_a\) whose restriction
to \(K\) has \(L^2\) class \(a\). It intertwines the \(K\)-action with left
translation. For \(X\) in the real Lie algebra and \(g\in G\), the derivative
at \(t=0\) of
\[
t\longmapsto F_a(\exp(tX)^{-1}g)
\]
is \(F_{d\pi(X)a}(g)\). This uses the real Lie action
`harishChandraLieOperator` on the smooth \(K\)-finite vectors.

Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VII
§1, printed pp. 168–169, describes the norm, the Hilbert completion and
the left-translation action in the induced picture. The comparison
formalizes pointwise differentiation in that picture, as used in the
calculation at the identity in Proposition 8.22, printed p. 225.
