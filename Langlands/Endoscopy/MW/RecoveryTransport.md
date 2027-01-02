# Equivariance of recovery for embedded endoscopic Levis

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.3.4, pp. 62–63, recover a pair up to equivalence. The relations in
I.4.11 (1)–(3), p. 95, use each embedded Levi, its relevance and the
automorphisms of the corresponding pair. `RecoveryTransportStatement`
derives the compatibility of these indices in a fixed ambient matrix
chart over a characteristic-zero field. Use a common reference cocycle
which is the actual cocycle of both data.

Each specified ambient equivalence $u$ induces a unique bijection $t$
of embedded indices satisfying `DatumLevi.TransportsRecovery`. It acts
on the extensions by conjugation, preserves existence of rational placement
and preserves relevance as defined by `RelevantIn`. Thus it respects the
two cases of irrelevance separately. Given a recovery of $I$ at $x$, the
image has one in the same rational chart at $xu^{-1}$ with the same
rational comparison and pair equivalence given by the identity. Between
arbitrary recoveries of $I$ at $x$ and $K$ at $y$, the equality $tI=K$
holds precisely when $yux^{-1}$ gives the pair equivalence.

For automorphisms these bijections form a permutation action. In any
recovery at $x$, an automorphism $u$ fixes the embedded index precisely
when $xux^{-1}$ belongs to the pair automorphism group. This statement
concerns the indices and matching sets. It does not impose any equalities
on test functions or compare independently chosen realizations of one
pair.
