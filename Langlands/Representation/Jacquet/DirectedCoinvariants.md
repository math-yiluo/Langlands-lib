# Jacquet coinvariants of a directed union

`Langlands.Jacquet.IsDirectedCover U K` says that any two subgroups in the
family `K` lie in a third member and that their set-theoretic union is `U`.
The index type has its own universe and needs no order. In particular, a
one-member family consisting of `U` satisfies the definition. All members
are subgroups of the original group, so `IsDirectedCover.le` gives the
inclusion `K i ≤ U` directly.

This is the algebraic step behind Vignéras, *Représentations ℓ-modulaires
d'un groupe réductif p-adique avec ℓ ≠ p* (1996), I.4.10(a), printed p. 34
(PDF p. 52, `provided-74667a7cddb3bdafff85f01c658605ce7d929f6da73950d79457c46bcd761dd4`,
SHA-256 `4d2daeee16515f994dfb04157915179b55b30d5bf2f874a16f13e7cb6fa7d657`).
There the family is an increasing sequence of compact open subgroups of
invertible pro-order and the kernels are those of the averaging operators.
The results here concern kernels of the quotient maps alone. They apply to
any commutative coefficient ring and any module, with no topology or
smoothness hypotheses.

For the relations in `Jacquet.Coinvariants`, every generator for a subgroup
is a generator for any larger one. This proves `monotone_relations` and, via
`mk_eq_zero`, persistence in `mk_eq_zero_mono`. Each generator for the union
uses one element of the union, hence belongs to one member's relation span.
This gives `relations_eq_iSup_of_cover` even without directedness.

For a directed cover, these spans are directed too. The cover contains the
identity, so the index type is inhabited. Membership in the supremum is
therefore membership in some span. This proves `mk_eq_zero_iff_of_directed`.
For `forall_mk_eq_zero_iff_of_directed`, induct on a finite set of vectors.
Use the member containing the identity for the empty set. At an insertion,
enlarge the two witnessing subgroups to one common member and use persistence
for both. Conversely, the single-vector result applies to each vector.
