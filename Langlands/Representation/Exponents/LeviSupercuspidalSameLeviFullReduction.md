# The full same-Levi corollary from association and cuspidal embedding

This module derives the Corollary of Renard VI.5.4 from the Theorem and the
represented VI.2.1 Corollary `LeviCuspidalEmbeddingStatement`.
`LeviSupercuspidalInductionSameLeviProof` applies the reduction using
`leviSupercuspidalInductionAssociation` and `leviCuspidalEmbedding`.

`LeviSupercuspidalSameLeviFullReductionStatement` is the Prop-valued
implication from the full represented association proposition at carrier
universes `v` and `max u v`, and from unrestricted cuspidal embedding at
carrier universe `max u v`, to the exact full
`LeviSupercuspidalInductionSameLeviStatement` at `v`.
`leviSupercuspidalSameLevi_of_association_embedding` proves that implication.
The two association instances are the same universe-polymorphic
proposition at two carrier universes; both are explicit hypotheses of this
reduction.

The first two conclusions use identity association of the same inducing
representation and the same Levi embedding, as implemented in
`LeviSupercuspidalSameLeviReduction`. For the third, apply cuspidal
embedding to the given irreducible actual subquotient `sigma`. The
irreducible supercuspidal quotient of the resulting Jacquet module has the
same carrier universe as `sigma`, namely `max u v`.
The helper `exists_sameLevi_embedding_of_common_constituent` lifts the
original inducing representation, compares its normalized induction,
obtains association from the common constituent, and transports the
embedding to a parabolic with the original Levi inclusion and original
inducing representation.

This is the proof route of Renard, *Représentations des groupes réductifs
p-adiques*, 9 July 2026 version, VI.5.4 Corollary and proof, printed p.175 /
PDF p.181; the input corollary is VI.2.1, printed p.139 / PDF p.145. The
registered source is `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Field and carrier universes, actual parabolic data, canonical topologies
and every proper-parabolic supercuspidality test remain those of the
published corollary. The module proves the corollary only under these
hypotheses.
