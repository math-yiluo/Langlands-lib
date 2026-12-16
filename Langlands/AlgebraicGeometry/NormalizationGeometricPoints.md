# Geometric points of normalization spaces

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 91 after Proposition 5.1.2 and p. 92 before Proposition
5.2.1, compares geometric points of the space of simultaneous
normalizations with points of the parameter scheme.

`Langlands.AlgebraicGeometry.NormalizationGeometricPointsStatement`
extracts the common comparison for $y:Y\to A$. Assume that for every
algebraically closed field $K$ and parameter $a:\operatorname{Spec} K\to A$,
the map $Y_a\to\operatorname{Spec} K$ satisfies `IsReducedCurveFamily`.
The statement contains the following assertions.

* There is a `NormalizationFamily y a` over each such parameter. Every
  such object satisfies `IsCurveNormalization` on its map to $Y_a$.
* For any universal family over $p:B\to A$, the map $B(K)\to A(K)$ is
  bijective for every such $K$.
* If a finite group acts on $Y$ over $A$, an equivariant normalization
  exists over each geometric parameter. Any isomorphism of underlying
  normalizations over $Y_a$ between two equivariant objects intertwines the
  actions. For any universal equivariant family over $E\to A$, the map
  $E(K)\to A(K)$ is bijective as well.

The hypotheses concern only the geometric fibres. Existence of the
universal families is a separate representability question. The action
comparison is motivated by uniqueness of the lift of an automorphism of a
reduced curve to its normalization. This gives a way of comparing the
point sets without choosing action data on different normalizations
independently.
