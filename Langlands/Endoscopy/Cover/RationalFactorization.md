# Rational surjectivity for a Borel pair

`RationalFactorizationStatement` gives the rational-point step in T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.3,
Lemma 2.3.2, p. 21.

Let $G$ be a connected reductive group over a field $k$. Fix an admissible
choice, so the maximal torus $j:T\to G$ lies in a geometric Borel defined
over $k$. Write $p:C\to G$ for the simply connected cover of the derived
subgroup followed by its inclusion. The full preimage $U=C\times_G T$
is an induced torus, in the sense of a permutation basis for its character
lattice over a finite Galois splitting field. Moreover every $g\in G(k)$
can be written

$$g=p(c)j(t),\qquad c\in C(k),\quad t\in T(k).$$

This is `HasRationalFactorization`, with the simply connected factor on
the left as in the semidirect product presentation. Neither the action of
$T(k)$ on $C(k)$ nor a topology on $k$ is needed for this assertion.
