# Transport of sections over a base

This is a derived ingredient for comparing the generic representations in the
proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.7,
Proposition 7.7.4, pp. 129–131. The calculation applies to any commutative
condensed coefficient ring $Λ$ and any module object $N$ on the pro-étale
site of a scheme $B$.

Let $a:S\to T$ lie over $B$, with structure maps $c=ba$ and $b$.
Pulling a section of $b^*N$ back along $a$ amounts to pulling back the map
from the unit and composing with the unit and composition comparisons.
`sectionTransport_add` proves additivity since the functor is additive and
composition is bilinear. If $a$ is an isomorphism, `sectionTransport_bijective`
uses full faithfulness of pullback and the two comparison isomorphisms.
`sectionTransport` bundles this bijection as an equivalence of sets.

For $f:B\to X$ and a module object on $X$, `sectionTransport_base` identifies
pullback of sections over $X$ with pullback over $B$ after using the composition
comparisons at $b$ and $c$. The proof cancels the comparison at $(a,b)$,
uses the associativity identity for the three pullbacks, and cancels the
opposite transports along the associativity equality of scheme maps.
