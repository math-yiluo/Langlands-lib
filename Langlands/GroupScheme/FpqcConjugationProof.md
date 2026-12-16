# Gluing the isomorphisms given by conjugation

`Langlands.GroupScheme.fpqcConjugation` proves `FpqcConjugationStatement`.
It implements the descent step for commutative stabilizers in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §2.1, pp. 29–30.

First, `FpqcConjugation.localIso` interprets the conjugating point $g$
over $U$ as an equality of the ranges of the closed immersions
$\operatorname{Int}(g)\circ i_U$ and $j_U$. The comparison
`baseChangeBasePointsEquiv_pulledBackPoint` identifies the two descriptions
of $g$ as a section of the base changed group. The equality of ranges
yields an isomorphism of the two source group schemes over $U$.

For any two maps $a,b:V\to U$ over the base, the difference
$(a^*g)^{-1}b^*g$ comes from $H(V)$. It centralizes the image of $H$
after every further restriction by commutativity. `conjugation_eq` uses
`HomScheme.conjugationFamily_eq_iff` to conclude that the two conjugation
maps agree. Evaluating the local isomorphism on $a$ and $b$ therefore
gives equal maps after composition with $j_V$. Monicity cancels $j_V$.

`compatible_of_evaluate` applies this equality to the projections of
$U\times_S U$. Cancelling the pullback comparisons gives the equation
for the canonical descent data. `Descent.Solution.descendIsoOfFpqc`
descends the compatible isomorphism and its inverse. The resulting
isomorphism satisfies the conjugation formula by the base change formula
for descent. Faithfulness of fpqc pullback on scheme morphisms and
monicity of $j$ give uniqueness.
