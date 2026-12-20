# Reflection of supercuspidal Jacquet exponents

`RationalExponentReflectionStatement` isolates the occurrence implication used in the proof of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), p. 125, from the derivative duality of Lemma C.2.3, pp. 168–169. It does not assert equality of derivatives with multiplicities.

Let $F$ be a nonarchimedean local field, $E$ a field over $F$ with local field data $T$, and $G$ a Hausdorff locally compact totally disconnected topological group. Give $E$ the topology of $T$. Take a classical parabolic system $C$ and a rational realization $R$ over $F$. This supplies a topological group isomorphism from the rational point group of a connected reductive group and identifies the chosen maximal proper parabolics and Levi data with standard ones up to conjugation. Fix a bicontinuous $F$-automorphism $c$ of $E$. The intended cases include the identity and quadratic conjugation.

## Geometry

`Opposition` requires the following for every maximal proper $P$ of $C$. Write $J$ for its standard subset, $n$ for the GL size, and $e_P$ for the standard Levi coordinates obtained from $R$. Choose a normalizer lift $w$ of `longestRep` at $J$. Put $J'=$ `associatedSubset` at $J$. The map `transport` from the standard Levi at $J$ to that at $J'$ is the map along which the rational Jacquet compatibility identity pulls back representations.

* A maximal proper $Q$ in the system admits rational data at $J'$ of the same GL size, giving coordinates $e_Q$. These data can differ from the ones selected by $R$ at $Q$.
* The inverse of `transport` sends $(g,1)$ in $e_Q$ coordinates to $(b\,{}^tc(g)^{-1}b^{-1},1)$ in $e_P$ coordinates for a fixed $b\in\mathrm{GL}_n(E)$. Here $c$ acts entrywise and the matrix after $b$ is the inverse transpose of $c(g)$. There is no prescribed formula on the remaining factor.
* `StandardBlocks` requires `BlockCondition` for each inner standard parabolic of the Levi at $J'$, indexed by a subset of $J'$. Either it contains the entire distinguished GL factor, or its unipotent radical contains a GL conjugate of the radical of a proper GL block parabolic in that factor.

These are explicit geometric hypotheses. The statement does not construct the realization or verify them for specific families.

## Implication

Let $\pi,\pi'$ be irreducible admissible smooth complex representations of $G$ satisfying `IsAubertDual`. This supplies finite length, a series index $I$ for $\pi$, and the equality $D_G[\pi]=(-1)^{|I|}[\pi']$ after transport to rational points, with $D_G$ the rational alternating operator. Then `C.AubertExponentReflection T π π'` holds. Whenever a maximal normalized Jacquet module of $\pi$ has an irreducible product constituent whose GL factor is a real determinant twist by $s$ of an irreducible unitarizable supercuspidal, such an occurrence exists for $\pi'$ at $-s$. The residual representation and the parabolic may change. This is the predicate in `FirstWitnessInputs`.
