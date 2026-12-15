# Extra conjugate-dual pairs from a partition

The signs in AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Corollaries 4.4.5 and 4.5.3, involve $r(\psi)-r(\psi_+)-r(\psi_-)$. This module computes the difference on the Jordan–Hölder multisets of the infinitesimal Weil parameters for families of GL Arthur classes of common parity over a quadratic extension of $p$-adic fields.

For an involution $D$, let $R(M)$ be the set of fixed points of odd multiplicity in a multiset $M$. By addition of counts modulo two, `residual_add` identifies $R(M+N)$ with the symmetric difference of $R(M)$ and $R(N)$. If $M$ is stable under $D$, a labeling by pairs and distinct fixed points gives $|M|=2r(M)+|R(M)|$. Apply this to $M$, $N$, and $M+N$ and use inclusion-exclusion to obtain `pairCount_union`,

$$r(M+N)=r(M)+r(N)+|R(M)\cap R(N)|.$$

For a bijection from a disjoint union of two finite index sets to the family indices, `pairOverlap` is this intersection with $D$ given by conjugate duality. `infinitesimalPairs_split` proves the formula by restricting the parity pairings on representatives, summing the resulting stable multisets on each side, and reindexing the total multiset along the bijection. Thus each extra pair accounts for one common unpaired class. No choices of pair labelings enter the answer.
