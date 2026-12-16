# Continuous characters of twisted elliptic cohomology

This is a coordinate calculation on the geometric side of the pairing in Kaletha, arXiv:2210.02519v2, §5.2, (5.2.1), for the torus used in AGIKMS, arXiv:2410.13504v3, Appendix E.1. The use of characters on opposite components comes from Kaletha–Mezo, arXiv:2605.06922v1, Proposition 5.1.1. The calculation describes the continuous dual of one quotient. Identification with the Weil group side and normalization of the arithmetic pairing are separate questions.

## Topology

Use the cycles and boundaries of `RealEllipticCohomologyStatement`, with the subspace topology on cycles and the quotient topology on $H^1$. Write $D=\{\pm1\}^{m+1}$. The comparison map $c:D\times (S^1)^m\to H^1$ sends $(z,u)$ to the class of $(z,(u,1))$. The module proves continuity of $c$ and shows that its algebraic bijectivity makes it an isomorphism of topological groups.

Indeed, each boundary has a positive real norm in every coordinate of the first member and trivial fixed coordinates in the second member. Assuming the algebraic classification, these conditions with *nonnegative real part* in place of positivity suffice. Divide a cycle by its sign and circle representative to obtain a boundary. A negative sign would negate the corresponding real part and contradict positivity of the boundary. Every fixed circle coordinate of the representative must equal one. Thus the boundary subgroup is closed, the quotient is Hausdorff, and compactness of the source makes the inverse continuous.

## Character formula

`RealEllipticFourierStatement` states that for every $m$ there is a unique group isomorphism from $D\times\mathbb Z^m$ to the continuous characters $H^1\to\mathbb C^\times$ with
$$
  F(s,n)(c(z,u))=B(s,z)\prod_{i=1}^m u_i^{n_i},
  \qquad B(s,z)=\prod_{j\,\colon s_j=-1}z_j.
$$
The coordinate formula uses the order two character on each sign and the integral characters of a circle. The isomorphism asserts that these exhaust the continuous characters and determine each one uniquely. The final, inverted coordinate contributes a sign and has no circle weight. For $m=0$ the empty product equals one.

Given the algebraic classification, `fourier` constructs the homomorphism by transporting the continuous product character `wave` through the inverse comparison. The module proves the formula on the class of every representative $(z,t)$ with $t\in (S^1)^{m+1}$ by discarding its last circle coordinate. It deduces bijectivity of `fourier` from the stated isomorphism. For an extension matching `MatchesLabel`, the product of evaluations at $s'$ and $(t,q(s')^{-1})$ is the value on this class of the character with signs $p(s')$ and the first $m$ shifted weights. This follows from symmetry of $B$ and vanishing of the last shifted weight.
