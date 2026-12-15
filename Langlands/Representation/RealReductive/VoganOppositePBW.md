# Coinduction on a complementary Lie subalgebra

Let $Q$ and $N$ be complex Lie subalgebras of a finite-dimensional Lie algebra
$\mathfrak g$, complementary as vector spaces. Given a left $U(Q)$-module $E$,
`complementRestriction` is the linear equivalence
\[
  \operatorname{Hom}_{U(Q)}(U(\mathfrak g),E)
    \longrightarrow \operatorname{Hom}_{\mathbb C}(U(N),E)
\]
obtained by precomposition with the enveloping map of the inclusion of $N$.
This is the direct-sum case of `pbwCoinductionIntersection`. By induction on
enveloping algebra expressions, every element of the enveloping algebra of the
intersection is scalar. Hence every linear map on the right satisfies the
intersection covariance in that theorem.

For a linear map $s:E\to F$ of coefficient spaces, `complementLift` acts by
postcomposition with $s$ in these coordinates. If $s$ is a section of a
$U(Q)$-linear map $q:F\to E$, the lift is a section of postcomposition by $q$
on coinduced vectors. Indeed postcomposition by $q$ preserves left covariance,
and the section identity can be checked after restriction. This construction
lets one use sections chosen for a compact group action even when they lack
$U(Q)$-linearity.
