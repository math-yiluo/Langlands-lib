# Rational representatives and their local profiles

`descentRepresentatives` proves `DescentRepresentativesStatement`. It uses
the argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.1(1), pp. 871–872, on the full set `outside V` as
in VII.8.1, pp. 916–917. This gives one choice of representatives before
imposing a profile or testing relevance.

## From conjugacy to finitely many double classes

Write $Z$ for the stabilizer of $\eta$, $N\le Z$ for the image of the
descent subgroup and $G^\Gamma$ for the fixed group. For each $y$ in
`outside V`, the assumed finite conjugacy cover supplies $z\in X_0$ and
$g\in G^\Gamma$ with

$$
  y^{-1}\cdot\eta=g\cdot(z^{-1}\cdot\eta).
$$

Thus $p=zg^{-1}y^{-1}$ fixes $\eta$. For each coset $q$ of $Z/N$ let
$s(q)$ be the representative chosen by `Quotient.out`. The map in
`finite_classes` sends $(z,q)$ to the ambient double class of $s(q)^{-1}z$.
At $q=pN$, `QuotientGroup.mk_out_eq_mul` gives $s(q)=pa$ with $a\in N$.
Consequently

$$
  s(q)^{-1}z = a^{-1}yg,
$$

which represents the double class of $y$. The range is finite because
$X_0$ is finite and $N$ has finite index in $Z$. Containment in this
range suffices, so arbitrary pairs $(z,q)$ need not yield points of
`outside V`. The coset argument uses no normality assumption.

Conversely, if $z=ayg$ with $a\in N$ and $g\in G^\Gamma$, then
$y^{-1}\cdot\eta=g\cdot(z^{-1}\cdot\eta)$ since $a^{-1}$ fixes $\eta$.
The same decomposition proves `same_profile`. The localization square
sends $a$ into the local descent subgroup and equivariance sends $g$
into the local fixed group, preserving each local double class.

## Restriction of representatives

Choose a subset of `outside V` on which the double class map is injective
and has the full image. Finiteness of the image makes the subset finite.
For any system $R$ of representatives, `restrict_reps` restricts its
bijection to any predicate on the profile. Injectivity passes to the
subset, and `same_profile` ensures that a representative of a class with
the specified property still has it. Equality with a fixed tuple gives
the bijection for the corresponding fibre.

For relevance, `relevant_iff` uses `GoodAway`, the hypothesis from
VII.5.5(4), p. 822. At $v\notin V$ the class of $y$ contains an element
of `K v`, so this hypothesis puts the class in the local relevance set.
On `outside V`, relevance at all places is therefore equivalent to testing
the profile at $V$. Applying `restrict_reps` to that test yields the
second bijection.
