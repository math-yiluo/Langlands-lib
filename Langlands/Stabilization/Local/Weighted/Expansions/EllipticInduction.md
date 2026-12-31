# Elliptic restriction in inducing coordinates

`EllipticInductionStatement` is a conditional version of the elliptic
image lemma and the character calculations (3)–(7) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–332. It expresses the two sums in terms of the
indices on the inducing spaces themselves.

Take the topological extension `A` of `EllipticRestrictionStatement`,
with `A.Untwists`, finite quotient $D/q(Z(H))$, and Haar measures
$dg,dh$. Write $t$ for its base point and $i$ for the inclusion.
For a finite-length smooth admissible ambient model $Y$ with commuting
operator $T$, its character is the integrated trace with $T$ inserted.
It belongs to the span of the ambient irreducible characters. There is
a linear map $L$ on this span with range the twisted spectrum. It takes
the character of $Y$ to the trace for the admissible restriction along
$i$ with $\pi_Y(t)T$ inserted. Each integrated trace uses the Haar
measure of its own group.

`InducingLabels` supplies the function and normalization data of
`PermutedCharts`, a factorization of the operator, and a model for
each index fixed by the permutation of the inducing summands. These
models use the operators on the fixed inducing spaces as in `FixedAction`.

* In (6), with labels for $Y$ and $T$, its character is the sum of the
  ambient model characters over those fixed indices.
* In (7), with labels for the restricted representation and $\pi_Y(t)T$,
  its image under $L$ is the sum of the twisted model characters over
  the fixed indices. In either formula a permutation without fixed points
  gives zero, and repeated labels count separately.
* For `ConjugateCharts` as in (4), the same image is the character of
  the base model multiplied by the number of coordinates, as in (3).

For two families of labels, `InducingComparison` asks for (7) on each
ambient label passing the ellipticity tests and for (4) with a nonempty
index set and (6) on a common ambient model for each passing twisted
label. In both directions it asks for `Matches` on the fixed indices,
using quotient-action and rank-one comparisons as in `EllipticCriterion`.
Then $L$ maps the ambient span of passing characters onto the twisted
span of passing characters.

The result requires the inducing data, the function models, the comparisons
of meromorphic factors and their normalized limits. It does not construct
the discrete-series decomposition or identify the test families for all
reductive groups.
