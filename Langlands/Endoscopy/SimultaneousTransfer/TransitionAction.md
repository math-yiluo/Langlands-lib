# A group action on auxiliary tests from chart changes

`TransitionAction` gives sufficient data for constructing the symmetries
of one [local matching](LocalCoordinates.md). It is motivated by the
actions on auxiliary tests and stable classes in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.5–6 pp. 35–40,
I.3.2 p. 59 and I.3.4 p. 63 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The construction applies to representatives acting compatibly on the
rational charts. Identification of the group of representatives and
any further factorization through a quotient are separate questions.

## Data

Let $R$ act by source and target chart isomorphisms, with multiplication
in the order $gh$ for applying $h$ then $g$. Require the two charts for
each $g$ to align on the norm data, and give a character
$t:R\to\mathbb C^\times$ for the source scalar. For each $g$, supply

* a [transition character](TransitionCharacter.md) $\chi_g$ of the
  corresponding ordinary fiber product,
* the volume and joint kernel conditions of
  [TransitionAlignment](TransitionAlignment.md), and
* the root and cycle comparisons of
  [TransitionNormalization](TransitionNormalization.md) with the
  permutation given by the source chart.

Require the identity $\chi_{gh}(a,c)=\chi_g(b,c)\chi_h(a,b)$ whenever
all three pairs lie in their respective ordinary fiber products. This
is a condition on group characters. The multipliers on the twisted
spaces have free initial values, whose compatibility must be proved.

## Normalization and composition

`Moves` relates matching pairs by the prescribed source permutation
and the paired auxiliary lifts. The anchor construction and the
relative comparison give a `symmetry` for each $g$ satisfying
$$
\Delta(y)=w_g(p,q)t(g)\Delta(x)
$$
whenever $x,y$ are related and have auxiliary coordinates $p,q$.
Indeed the quotient identity with a chosen anchor gives the displayed
formula by cancellation. `normalization` recovers the top condition
when the source chart is the identity and $t(g)=1$. `pairAction`
recovers the Levi condition given forward compatibility, the chart of
a rational normalizer $n$ and $t(g)=\omega(n)^{-1}$, with the convention
of [PairAction](PairAction.md) for conjugation on the left.

For the group law assume that **one rational matching pair exists**.
By `exists_image` it can be moved first by $h$ and then by $g$.
Surjectivity gives the lifts, strong regularity of their projections
gives regularity of the lifts by [NormAuxiliaryRegular](NormAuxiliaryRegular.md),
and norm alignment transports the matching condition. The resulting
chain also relates its endpoints by $gh$. Apply the factor formula
three times and cancel the initial factor and the source scalars.
This proves the multiplier identity on that chain.

For any composable triple of lifts $p,q,r$, form its componentwise
displacement from this chain. The three displacements belong to the
ordinary fiber products, so the character identity and the multiplier
transformation laws give
$$
w_{gh}(p,r)=w_g(q,r)w_h(p,q).
$$
This is `weight_mul` on the full space of composable lifts. Evaluating
the test transformations along successive lifts proves `tests_mul`.
The transformation at the identity is idempotent and invertible, hence
the identity. `testAction` bundles the representation by complex
linear equivalences, and `symmetries` gives the set of chart symmetries
with the required closure on stable classes. The group law here uses
the existence of a matching pair even though the individual symmetries
can be constructed in the empty case.
