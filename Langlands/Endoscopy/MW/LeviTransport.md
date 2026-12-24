# Transport of embedded endoscopic Levis and their reverse pairs

`Langlands.Endoscopy.MW.LeviTransportStatement` describes the dual
indices of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.4, pp. 62–63, and I.4.11 (1)–(3), p. 95.
It gives the equivariance of the commutant construction implicit in the
independence of choices in I.3.4.

For an endoscopic datum \(E\), an index `C : DatumLevi E` records an
actual subgroup of the endoscopic L-group. Its `IsReversePair` relation
with an embedded Levi pair requires the specified commutants in both
the L-group and the twisted L-space. The smaller datum is elliptic and
has subgroup `C.group`, with the original parameter and cocycle. Such a
pair exists exactly when the dual of the reverse group is connected.

An equivalence \(x\) from \(E\) to \(F\) gives a bijection of their
embedded Levis. It conjugates the subgroup, the connected fixed center
and the reverse group. The image of \(C\) equals \(D\) exactly when
\(x\) carries the reverse twisted space of \(C\) to that of \(D\).
For any reverse pairs for these indices this is also equivalent to \(x\)
being an equivalence of the pairs. Thus one can track different embeddings
in a single datum even when the associated pairs are equivalent.

The automorphism group acts by permutations of the embedded Levis.
Every element inducing an inner automorphism on the endoscopic dual acts
on all these Levis by a single conjugation from that dual. For a fixed
equivalence \(x\) of pairs from \(P\) to \(Q\), all equivalences between
them form the coset \(\operatorname{Aut}(Q)x\). This is the ambiguity
for the invariance in I.4.11 (1). The statement concerns the dual indices
prior to the tests of correspondence and relevance over the local field
and makes no assertion about constant terms of functions.
