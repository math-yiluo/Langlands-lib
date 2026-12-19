# Toral coordinates from geometric conjugacy

Let $M$ be a group over $F$ with a pinning over the separable closure $K$
and rational torus $T_0$. The integral character identification $e$ on
$T_0$ is a `PinnedChart` if every reflection of the pinned datum is
identified with a reflection in the given set of Levi roots, and if the
rational action on the characters of $T_0$ is the given finite action
pulled back along the indicated homomorphism. The definition itself does
not require the target group of this homomorphism to be finite.

Suppose $T$ is a commutative group with a monomorphic inclusion into
$M$, and conjugation by a point of $M(K)$ restricts to an isomorphism
$c:T_K\to (T_0)_K$. Suppose the same conjugation takes the scalar
extension of an $F$-rational Lie vector to the image of a tangent vector
$\xi$ of the pinned torus. Write $X(y)=d(e(y))(\xi)$, expressed in Lean
as the second coefficient of the character value over the dual numbers.

`ConjugateToralChartStatement` says that $c^*e$ is a `ToralChart` at
$X$. Here `chartPullback` is precomposition with $c$, so the direction
of character transport is opposite to the direction of conjugation.
In particular, the statement asks for a Levi Weyl correction for each
Galois element and equivariance of evaluation on **all** characters.
It is independent of regularity and does not assert existence of the
conjugating point.

This is the geometric input to `ToralCentralizers`. It combines the
normalizer description of the Weyl action in `RootDatumWeylProof` and
`StarActionIndependenceProof` with the Galois rule for character values
in `GaloisTowerCharacterValue`, applied on the algebra of dual numbers.
The use of a monomorphic inclusion allows rationality to be tested after
mapping a tangent vector into the ambient group.
