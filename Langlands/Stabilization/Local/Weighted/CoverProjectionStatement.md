# The isotypic projection for a central covering

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, pp. 344–346, describe the transposes of the two test
maps. `CoverProjectionLaws` formalizes the projection and the displayed
factorization on p. 346. The field is non-archimedean of characteristic
zero. The untwisted chart, regular comparison of orbital measures and
discriminants, finite set of coset representatives, and separation of
finite orbit supports by invariant clopen cuts are explicit hypotheses.

`Passage` records the two linear maps \(P=\iota^*_{G^\star,G}\) and
\(R=\iota^*_{G,G^\star}\) by their test pairings, and the action \(L_u\)
on star tests by precomposition with the lift of \(x\mapsto u^{-1}xu\).
The forward map has codomain the distributions supported in
\(q(V^\star)\), with inclusion \(j\) into those supported in \(V\).
The reverse map pairs against almost compact tests constant in the
central coordinate. All pairings use the ambient normalized orbital
quotients. Existence of these maps is part of the conclusion.

In these coordinates the condition \(\operatorname{ad}(u)\gamma =
\omega(u)\gamma\) is \(\omega(u)\gamma([L_u\phi])=\gamma([\phi])\),
since the adjoint action on distributions tests against \(L_{u^{-1}}\).
The reverse map takes values in this subspace. One has \(PRj=1\), and
the projection \(p=RjP\) satisfies
\[
 (p\gamma)([\phi])=|U|^{-1}\sum_{u\in U}
          \omega(u)\gamma([L_u\phi]).
\]
Here \(U\) represents \(q(G^\flat(F))\backslash G(F)\), including the
central factor as in the decomposition on p. 345 and the finite action
on p. 346. The formula holds for every such system of representatives.
The fixed subspace is precisely the indicated isotypic subspace.
The statement includes \(p^2=p\), \(Pp=P\), and the linear equivalence
from this subspace onto the distributions supported in \(q(V^\star)\),
with inverse \(Rj\).
