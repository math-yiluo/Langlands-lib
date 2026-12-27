# Choosing the multiplier on simultaneous lifts

`TransitionCharacter.Compares` combines the changes of auxiliary data in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.5 pp. 35–38, with the Levi automorphisms of I.3.2–4
pp. 59–63 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It is a sufficient condition for constructing the normalized transition
in each of two situations.

* At fixed source, `Compares.normalization` constructs a transition
  satisfying `Transition.Normalization` given alignment of the norm
  charts over the identity.
* For a rational normalizer element $g$, `Compares.pairAction` constructs
  a transition satisfying `LeviMatching.PairAction` given forward
  compatibility of the ambient and Levi charts and alignment over the
  normalizer isomorphism.

## Relative comparison

`Carries` relates matching pairs whose auxiliary lifts are paired and
whose source coordinates correspond by a specified permutation $k$.
For $k=1$ this gives `Transition.Linked`. On a single Levi with the
normalizer permutation this gives `LeviMatching.Moves`.

Fix a [transition character](TransitionCharacter.md) $U$ with character
$\chi$. Require identification of the root terms for each corresponding
pair, and the [common complex comparison](TransitionPairing.md) for any
two such correspondences. The group element in the latter is prescribed.
For simultaneous lifts $P=(p,q)$ and $R=(r,z)$ it is $PR^{-1}$.
By `TransitionPairing.relative` the relative factor changes by
$\chi(PR^{-1})$. This is exactly $w(P)/w(R)$ for **every** choice of
origin and initial value in `U.transition`, proving `Compares.ratio`.

## Absolute normalization

Write $x,y$ for corresponding matching pairs with simultaneous lift $P$,
and $t$ for a fixed source multiplier. `exists_anchor` chooses the origin
$P$ and the value
$$
c=\Delta_2(y)\bigl(t\,\Delta_1(x)\bigr)^{-1}.
$$
Hence $\Delta_2(y)=w(P)t\,\Delta_1(x)$. If there is no such pair,
the anchor implication is vacuous. The twisted fiber still has a point
by surjectivity of the second auxiliary projection, and one can use the
initial value $1$. `unique_of_factor` proves uniqueness of the weight
on the whole fiber for fixed character and $t$ whenever one pair is
available. Cancellation determines the value there and the character
law determines it everywhere else.

At fixed source take $t=1$ and apply the criterion in
[ChartNorm](ChartNorm.md). For the action by $x\mapsto gxg^{-1}$ take
$t=\omega(g)^{-1}$ and apply the criterion in
[NormAuxiliaryRegular](NormAuxiliaryRegular.md). The inverse follows the
convention of [PairAction](PairAction.md) and I.2.1 p. 28, differing
from the printed choice on p. 59. `Transition.Normalization.factor`
and `LeviMatching.PairAction.factor` propagate the chosen value to all
corresponding pairs. The construction leaves the character, the
geometric and cohomological inputs, and measure compatibility to be
verified in an application.
