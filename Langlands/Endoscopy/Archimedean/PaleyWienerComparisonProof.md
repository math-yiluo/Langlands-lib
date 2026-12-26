# Comparing the two Paley–Wiener topologies

`Langlands.Endoscopy.Archimedean.PW.paleyWienerComparison` proves
`PaleyWienerComparisonStatement` of `PaleyWienerSpace`.

At fixed $r>0$, `Data.full_iff_onAxis` obtains the individual bounds
by dropping $d(e)\ge 0$ from the weight and obtains the imaginary bounds
by restriction. Conversely, fix $N$ and take the constant $C$ supplied
uniformly on the imaginary duals. Apply `imaginaryAxisBound` of
`PaleyWienerEstimateProof` at each index with this $C$ and that slice's
individual bound. Each conclusion has constant $C$, so the bound is
uniform over the full disjoint union.

`Data.seminorms_eq_axis` uses the imaginary seminorm itself as $C$.
`point_le` supplies its boundary inequality and `seminorm_le` passes
the resulting full estimate to the supremum. The reverse inequality is
restriction of the supremum. Since `seminorm_le` only needs a nonnegative
bound, these arguments also cover an empty index set $E$, where both
suprema are zero.
Finally the two sets of topologies defining the locally convex inductive
limits coincide. For each topology considered on the union, the continuity
conditions on every inclusion agree by the fixed-radius seminorm equality.
Taking infima yields equality of the topologies and hence continuity of
the identity in both directions.

This proves the lemma of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), IV.1.3, printed p. 430, that the
inclusion of their space $PW$ in $PW^\natural$ is a bijective
homeomorphism. The identity on families realizes it here. The equalities
at each fixed radius are the strengthening described in
`PaleyWienerSpace`. The proof on pp. 430–432 only embeds the radius $r$
stage in the radius $r+\epsilon$ stage.
The retained source is `moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
