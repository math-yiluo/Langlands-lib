# The first doubled line on the split orthogonal tower

`InitialPlaneStatement` treats the exceptional step from the split
degree-zero group to the split orthogonal plane in the
[weighted packet comparison](InitialTableLine.md). The comparison is
used for the signs in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.2 and §7.3, printed pp. 122–129. This derived criterion uses
the [binary packet decomposition](../Classification/BinaryPairing.md)
because `PacketTable.Presentation` excludes the rank-one GL step at
this endpoint.

Take good tempered occurrences $x,y$ at these groups, with the two
labels of $y$ both equal to $(b,1)$. Assume that equal labels there
identify equal blocks, and that the pairings at both keys are bijective.
The operator $A_b$ must record actual constituent vectors for the
segment at $(b,1)$ on the listed Levis. Fix such a Levi from $x$ to $y$.

Suppose the identity subgroup of the target has index two, with a
chosen representative of the other coset. Require a character $\chi$
of the identity subgroup with open kernel, invariant by conjugation by
this representative. Every target member must contain a $\chi$-line,
and the normalized induction from $x$ must be equivalent to smooth
induction of $\chi$ to the full group.

Then `InitialTableLine.Addition` holds. The source has trivial component
group, so its weighted identity only tests the sum of both extensions.
No choice of sign for the reflection enters the conclusion.
