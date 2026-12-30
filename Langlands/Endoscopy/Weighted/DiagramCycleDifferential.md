# First return of the translated differential

For the signed restricted roots in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, the relevant automorphism is a pinning automorphism followed by conjugation by a torus element. The following differential calculation applies `DiagramCycleSign` to that composite.

Let $p$ be a split pinning over a field, $C$ a based root datum automorphism, and $\sigma$ an automorphism of the pinning. Suppose the inverse coweight equivalence of $C$ acts by postcomposition with $\sigma$ on cocharacters. The perfect pairing then identifies the root permutations. The differential of $\sigma$ gives a `PinnedAction` by transport of weight spaces, functoriality of the bracket and the identity on pinned vectors under the diagram permutation.

Write $A$ for this differential and $B$ for `translated`, the differential after including conjugation by a rational point $u$ of the pinned torus. On a nonzero vector $v$ on the line of $i$, `translated_power` proves

$$
 B^n v=\chi_n(u) A^n v,\qquad \chi_n=\sum_{k=1}^{n} C^k(i).
$$

Indeed the differential of the inner automorphism is the adjoint action. The weight-space equation evaluated over the base field contributes the character of the image root at every step. This explains why `orbitCharacter` begins with $C(i)$.

At the minimal period $d$, `orbitCharacter_apply` reverses the finite sum. Pairing the $(d-k)$th root with $x$ is equivalent to pairing $i$ with the $k$th twist of $x$, yielding exactly `diagramRootSum`. In characteristic zero `translated_return` now gives $B^d v=\chi_d(u)\epsilon_i v$, with $\epsilon_i=-1$ for a doubled restriction to the fixed cocharacters and $+1$ otherwise.
