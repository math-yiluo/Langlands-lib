# Same-Levi comparison from the represented association theorem

This module proves the deduction of points 1 and 2 of the Corollary of Renard
VI.5.4 from the represented VI.5.4 association theorem. The association theorem
is an explicit premise, and the subrepresentation conclusion of point 3 is not
asserted here.

`LeviSupercuspidalSameLeviComparisonFromAssociationStatement` is a proposition
defining that implication. Its conclusion retains every field, local-field,
topology, ambient connected-reductivity, local-compactness and nonarchimedean
group quantifier of the published `LeviSupercuspidalInductionSameLeviStatement`.
The field and inducing carrier universes are independent. It allows every
actual rational parabolic `P = MN` and every second actual rational parabolic
`Q = MU` with the same composite Levi embedding into the ambient group.
Irreducibility and supercuspidality of the inducing representation are precisely
the published predicates, with the latter written out for every proper actual
parabolic of `M`. All point topologies and Levi instances are the published ones.

Its conclusion is that the two normalized inductions have the same
Jordan–Hölder factors with multiplicities, using the published underlying-object
filtration predicate, and that there is an intertwiner from the first to the
second with a nonzero value. The statement covers each ordered pair of
parabolics, just as the exact corollary does.

`leviSupercuspidalSameLeviComparisonFromAssociation` proves the implication.
It specializes the assumed association theorem to the same Levi group and
the same inducing representation. The association witness is the identity
rational point of the ambient group, the identity group-scheme isomorphism of
the Levi, and the identity linear equivalence of the representation carrier.
The hypothesis that the Levi embeddings agree proves the conjugacy equation,
using the published fact that conjugation by the identity point is the identity.
The rational-point map of the identity Levi morphism supplies the intertwining
equation. The equivalences in the association theorem then give
Jordan–Hölder comparison and a nonzero intertwiner.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition of 9 July 2026, VI.5.4 Corollary and its proof, printed p.175 /
PDF p.181, with the Theorem on printed pp.173–174 / PDF pp.179–180. The
registered source ID is `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Renard makes this specialization with the same inducing representation.
The Lean implementation supplies the literal identity conjugacy and uses the
published represented theorem's four-condition equivalence.

For point 3 of the corollary, `LeviSameLeviEmbeddingReduction` uses association
to recover the original Levi embedding and inducing representation from a
cuspidal embedding. `LeviSupercuspidalSameLeviFullReduction` supplies that
cuspidal embedding via VI.2.1 and combines the resulting existence assertion
with the two comparisons.
