# Descending invariant tensors to local points

In the comparison in Arthur, *A stable trace formula III*, §8, Lemma 8.1
and its proof (pp. 118–124), local points of the same torus at different
places are identified. This module states the algebraic descent calculation
that allows a common module of units to be used in such an identification.

Suppose $E/F$ splits the affine commutative group scheme $T$ as a torus,
$K/F$ is a field extension, and $L/K$ is finite Galois with an embedding
of $E$ over $F$. Write $D=X_*(T_E)$. Assume the action of
$\operatorname{Gal}(L/K)$ on $E$ is given by a surjection $m$ onto
$\operatorname{Aut}_F(E)$. Let $M$ be a module for the latter group, with
an equivariant isomorphism $q$ from its restriction along $m$ to $L^\times$.

`TorusPointDescentStatement` asserts the existence of an additive equivalence
$$
e:(M\otimes_{\mathbb Z}D)^{\operatorname{Aut}_F(E)}\simeq T(K).
$$
The point $e(a)$ extends to the point of $T(L)$ obtained by applying
$q\otimes 1$ to $a$ and then evaluating cocharacters. This composite is
`TorusNorm.localEvaluation`. Multiplicative groups are written additively
and the scalars are a universe lift of the integers.

The formula comes from equivariance of tower evaluation and effective
Galois descent for affine points. Surjectivity makes invariance under the
restricted action equivalent to invariance under the original action.
The assertion concerns groups and specifies no topology on the points.
