# Twisted local occurrences in an irreducible unitary action

`IsTwistedOccurrence π ι θ ρ S` packages an irreducible admissible local
representation $\rho$ with a nonzero equivariant map into the restriction
of $\pi$ along $\iota$, and a linear equivalence $S$ satisfying
$S\rho(g)=\rho(\theta(g))S$. The occurrence map and $S$ are separate data.
In particular there is no assertion that the occurrence map identifies $S$
with the restriction of any chosen operator on the ambient space.
`IsTwistedOccurrence.comp` transports this predicate along a topological
group isomorphism compatible with the homomorphisms into the ambient group
and the two twists.

## Origin and proof

The predicate collects local hypotheses of the twisted trace factorization
in `GroupSchemeCuspidalRestrictedTraceFactorizationProof`. There are two ways
to produce it from an occurrence in an irreducible unitary action. In each,
the group of the given occurrence is locally compact, second countable,
Hausdorff and totally disconnected with Borel measurable structure. Its
action is strongly continuous, and its image together with its centralizer
generates the ambient group.

* For a preserved factor, let $J$ be the given occurrence and $T$ an injective
  bounded operator implementing the twist there. Then $TJ$ gives a nonzero
  occurrence of $\rho\circ\theta^{-1}$. The theorem
  `IsotypicTrace.isotypic_of_occurrence` identifies this representation with
  $\rho$. Evaluating the resulting intertwining identity at $\theta(g)$
  gives the desired orientation in `exists_twistedOccurrence`.
* For exchanged factors, start with the given occurrence on the first factor
  and a surjective bounded operator implementing the exchange on the pair.
  The theorem `RestrictedTensor.occurrencesSeparate` gives separation for
  the first action. `twistedOccurrence_exchangeRep` then combines
  `exists_exchangeOccurrence` with the irreducibility, admissibility and
  permutation identity of the external square in exchange coordinates.
