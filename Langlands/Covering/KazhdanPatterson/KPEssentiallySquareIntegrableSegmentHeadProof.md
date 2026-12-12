# Realizing essentially square-integrable representations by segment heads

`Langlands.KazhdanPatterson.kpEssentiallySquareIntegrableSegmentHead` proves `KPEssentiallySquareIntegrableSegmentHeadStatement`, the realization assertion in the last sentence of Zou, *Local metaplectic correspondence and applications*, Proposition 3.16. For the Hilbert-pairing Kazhdan–Patterson family in that statement, take an irreducible genuine representation $X$ of positive rank $r$ that is essentially square-integrable modulo the centre. We construct a cuspidal segment $\Delta$ of degree $r$, a central character $\omega$ and a segment head with the same smooth isomorphism class as $X$.

## Finding an ordered embedding

Choose Haar measure on the quotient by the centre and a character $\chi$ making the twist of $X$ square-integrable. Take $a$ to be a uniformizer. Its normalized absolute value and its valuation in the multiplicative value group are both below one. By `InducingScalar.exists_twist_factor`, the norm of $\chi$ on a lift of $a^n$ on any one block of size $d$ is $t^d$ for a common $t>0$.

Apply the multisegment classification to the smooth dual of $X$ with the inverse genuine character. This dual is irreducible, and admissibility identifies $X$ with its bidual. `InducingScalar.ordered_embedding` uses the uniqueness of reducibility exponents for both characters and the segment duality formulas. It orders the factors before dualizing the quotient so that $X$ embeds into a product $P$ of segment heads with nonincreasing weights for $a,t$.

## Why only one segment occurs

Irreducibility gives a nonzero vector, and the embedding sends it to a nonzero vector. Thus `InducingScalar.length_one` applies. The twisted central character forces the product of the twisted segment scalar norms to be one. By the ordering, the first such norm is at least one. With two or more blocks the scalar supported on the first block would have twisted norm strictly below one by `InducingScalar.strict_bound`. That estimate comes from evaluating normalized induction at the identity and testing square integrability on disjoint double cosets modulo the centre. The contradiction leaves exactly one segment.

## Identifying the head

In `segmentHead_of_singleton`, the degree sum for the singleton list gives $\deg\Delta=r$. Substitute this equality before comparing representations. Compatibility of the central character of $P$ permits `exists_singletonCosocle_hilbertFamily` to realize a head $Z$ of $\Delta$ as a product for the same ordering and character. Uniqueness for a fixed ordering gives $Z\simeq P$. Consequently $P$ is irreducible. Its irreducible subrepresentation $X$ is isomorphic to $P$, so the composite gives $Z\simeq X$. Applying `SmoothRep.isoClass_eq_iff` and adjoining the common rank yields the required equality in the dependent sum of isomorphism classes.
