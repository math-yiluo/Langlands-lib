# Iwasawa coverings from a maximal torus of the integral model

Let $G$ be a connected reductive group over a nonarchimedean local field $F$,
with integral model $B$ having connected reductive special fibre. Fix a Levi
inclusion $i:M\to G$. The auxiliary data `IntegralLeviTorus B i j` consist of
an integral torus model of $T$, a map of models inducing $T\xrightarrow{j}M\to G$
on generic fibres, and maximality of this composite as a torus in $G$.
These conditions isolate the part of the integral local data needed for the
Iwasawa decomposition, including after extension of the base field.

## Extending the cocharacter

Suppose that $i$ represents the centralizer of a cocharacter $\chi$ of $G$.
Then $T$ centralizes $\chi$. On points of every test scheme this says that the
image of $\chi$ lies in the centralizer of $T$, which equals $T$ by
`maximalTorusCentralizer`. In `IntegralLeviTorus.lift` we factor $\chi$ through
$T$, use `IntegralModel.torusModelCocharacter` to extend the factor to the
integral torus, and compose with the given map of models. Its generic fibre
square recovers $\chi$.

## From one Levi to all charts

For each rational parabolic $P$ with Levi $M$, `ScalarParabolics.presentation`
applied to a split component of $M$ supplies a cocharacter that defines $P$
and has centralizer $M$. Applying `lift` and transporting the dynamic parabolic
through the generic fibre isomorphism gives the hypothesis of
`IntegralModel.range_mul_integralPoints_eq_univ_of_cocharacter`. Thus
`IntegralLeviTorus.covering` gives $P(F) B(\mathcal O_F)=G(F)$, where the
product uses the images in $G(F)$. Given at least one such parabolic,
`IntegralLeviTorus.charts` applies `localVertices` to these coverings to obtain
an enumeration of all the parabolics with no repetitions of subgroup functors.
