# Common regular points belong to the equisingular support

`Twisted.TwistedEquisingularStatement` supplies the domain inclusion
needed when applying the germ argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 975–977, to common regular evaluations. The centralizer argument
uses the invariant cocharacter of vol. 1, I.3.1(9)–(10), pp. 55–56,
as in `Endoscopy.SimultaneousTransfer.LeviCentralizer`.

Let $j$ be the embedding of the twisted Levi and $m$ the underlying
group homomorphism. For a Levi point $p$ strongly regular in both spaces
and any model $i:Z\to G$ of the full twisted centralizer of $j(p)$,
there is a group scheme morphism $k:Z\to M$ with $m\circ k=i$.
In particular the neutral centralizer factors through $M$ at every
rational twisted conjugate of $p$.

Write $O$ for that rational orbit. It is an equisingular class in the
ordinary sense of `Weighted.EquisingularClass`. The discriminant-normalized
evaluation at $p$, with the character and neutral centralizer measure of
the Levi source, belongs to `sourceOver M O`. Consequently the span of
the common regular evaluations lies in `Weighted.equisingularSupport L`,
the domain used in the weighted expansions of `TwistedGerm`.
