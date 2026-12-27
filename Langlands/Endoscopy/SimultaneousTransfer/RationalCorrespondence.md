# Rational correspondences and their auxiliary lifts

The rational correspondence of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.8 pp. 11–12 and I.3.3 p. 60 is
expressed downstairs. The [matching rows](MatchingRows.md) of I.2.1
p. 28 and I.2.4 pp. 34–35 use lifts to an auxiliary extension
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
This module compares the two descriptions before division by rational
conjugacy.

## The full regular model

Over an algebraically closed field of characteristic zero, let $N$ be a
norm chart, $T$ its source torus, $e$ the pinned origin, and $t\in T$.
If the full point centralizer of $te$ is commutative, then
`NormChart.model_of_commutative` gives a `RegularModel` at $te$. Indeed,
fixed points of the adjoint automorphism are twisted stabilizer elements.
The [toral stabilizer theorem](../TwistedTransferFactor/StabilizerProof.md)
puts all of these in $T$, so [regular_of_fixed](NormFixed.md) applies.

Take an MW pair $(\delta,p)$ over a characteristic zero field, with the
source locally of finite type. The relation in `MW.LeviNorm.D` exhibits
$p$ geometrically as a conjugate of such a $te$. Transport commutativity
of the geometric point stabilizer back to $te$ and apply the preceding
construction. `NormData.model_of_D` then uses the conjugacy and descent
argument of [LeviClassDescent](LeviClassDescent.md) to obtain a regular
model for $p$ over the base field. The torus condition concerns the
identity component. Commutativity concerns the whole group.

## Projection and relevance

For a local matching $A$ over a nonarchimedean local field of
characteristic zero, `LocalMatching.RationalPairs` consists of the
rational pairs satisfying `MW.LeviNorm.D` for its norm chart.
`projectPair` sends $(\delta_1,p)$ to $(\pi(\delta_1),p)$ by the
[correspondence lemma](TransitionCompatibility.md). Conversely, for any
regular auxiliary point $\delta_1$, `locus_iff` identifies membership of
$p$ in its matching set with this downstairs condition. The regular model
just constructed gives the required source regularity and its base change
witnesses geometric strong regularity of the row.

`projectPair_surjective` uses surjectivity of the auxiliary projection and
[regularity of every lift of a strong point](NormAuxiliaryRegular.md).
Thus `relevant_iff` identifies [MW relevance](../MW/LeviRelevance.md)
with the nonemptiness used for the [action on tests](TransitionAction.md).
This allows individual strongly regular rows to have empty rational
matching sets.

`projectPair_eq_iff` says that equal projections amount to equality of
the source representatives and a unique central translation between
the lifts. The translating element comes from the kernel of $\pi$, and
uniqueness follows from the closed immersion of the auxiliary torus.
By `factor_on_fiber` the same element $c$ carries the normalized factor
from the first lift to the second by multiplication by $\chi(c)^{-1}$.
Apply the factor law with source conjugator one and the geometric
identity conjugacy after central translation. Both pairs are in the
matching locus, so the extended factors evaluate to their unit values.

## Restriction to a target Levi

Fix a target Levi embedding. For a downstairs MW pair whose target is
the image of $\delta$ in this Levi, `lift_levi` chooses a rational
auxiliary Levi lift of $\delta$. Its image upstairs is regular by
commutation with projection and ambient strong regularity.
[Semisimple descent](LeviSemisimpleDescent.md) and
[regular_of_ambient](TowerSeparation.md) give regularity in the auxiliary
Levi as well. The original source representative therefore occurs in the
ambient matching set of this lift. Together with `Excluded.empty` this
proves `excluded_iff`, the equivalence between exclusion of rational
correspondences on the semisimple downstairs Levi and the empty-row
condition in `LocalFamily.Compatible`. Deciding which embeddings satisfy
this exclusion requires further geometric information.
