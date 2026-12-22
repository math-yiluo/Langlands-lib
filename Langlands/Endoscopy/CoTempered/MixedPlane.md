# Mixed induction over a singleton base packet

`MixedPlane` adapts the argument around Lemma 7.6.1 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6,
pp. 132–135. The intended exceptional application is induction from the
trivial orthogonal group to a split plane inside the standard modules.
Here $p$ and $q$ present the smaller induction and its Aubert comparison.
The inner packet at $t$ is supplied directly. The base occurrence type is
assumed subsingleton, so at any base occurrence the inner summands may
be indexed by **all** occurrences at $t$. The construction also allows
an empty base, in which case the conclusion about marked heads is vacuous.

The hypotheses include the Aubert character comparison, standard modules
and head comparisons at both ranks, tempered diagonal packets, agreement
of the relevant group indices, a realization of $q$ and a finite group
action realizing the extended intertwiners for $p$. There are partial
parameter maps. A tempered residual class has a parameter, and an ambient
class with a parameter is tempered. The diagonal assignment and the
character comparisons for tempered induction are assumed. For each residual
head in the packet one must give jointly surjective equivariant maps from
the standard modules indexed by the packet at $t$ onto the actual
induction from that head. Constructing these maps for a particular group
is a separate problem.

`quotient` projects the maps onto the summands of the splitting of $q$.
To lift a tuple, first sum its images under the summand inclusions, lift
through the given surjection, and use the projection identities.
`injective` follows from distinctness of the ambient heads.

`inputs` uses the smaller-rank packet facts `StarMixedFacts` and `mixedHead`
for the residual transfer identity. The standard character formula puts
each nonzero factor in the image of the admissible classes, so all factors
other than the head have a parameter. The tempered bounds follow from
`TemperedInduction.bounds`. For the inner bounds the packet is the multiset
of its own occurrence indices. Each row is the whole multiset and two
distinct base rows are impossible. This yields `MixedInputs` with no
presentation or induction operator at $t$.

`action` assumes in addition the realization of $p$. The theorem
`mixedAubert` gives multiplicity freedom and disjointness on $p$ and
equality of the transported constituent multisets. `finiteActionOrder`
and `actsOfALIR` now give the scalar action on $p$. Over a residual head,
the multiset equality puts the dual of the marked constituent in the
semisimple quotient. `SemisimpleQuotient.heads` identifies it with an
ambient head indexed by an occurrence at $t$. Finally `mixedHead` at
ambient rank gives its multiplicity one and its sign on every component
via the erasure map.
