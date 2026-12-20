# Stabilizers of transported vectors on arbitrary tests

In Ngô, Lemma 3.5.4, the desired conclusion concerns conjugation of
centralizers as subgroups. `LieTransport.conjugates_over` passes from the
transport of a vector to such conjugation over any new base mapping to
the parameter test. The hypotheses are a self-centralizing Lie chart,
commutativity of the section stabilizer group scheme, and representing
subgroups for the two stabilizers over the new base.

Write $y=\operatorname{Ad}(g)\epsilon(c)$ for `translate` and
$z=\epsilon(d)$. A `LieTransport` supplies a tangent element of the
stabilizer of $z$ mapping to $y$. On each test, the infinitesimal group
point corresponding to $y$ therefore fixes the pullback of $z$ by
`tangent_fixes`. Any point fixing $z$ commutes on the thickening with
that infinitesimal point by commutativity of the section stabilizer.
Thus it fixes $y$ by the adjoint identity in the chart.

The stabilizer of $y$ is also commutative, as conjugating its points back
by $g$ puts them in the stabilizer of $\epsilon(c)$. The infinitesimal
point corresponding to $z$ fixes the pullback of $z$ by the tautological
property of the chart. The first implication shows that this point fixes
the pullback of $y$. Commutativity now shows that a point fixing $y$
fixes $z$. These arguments give `stabilizer_iff` after any change of test.

The pullback adjunction sends points of the action over a new base to
points of the original action. Hence a subgroup representing the
stabilizer of the new section at $d$ represents the stabilizer of the
pullback of $y$ as well. `Conjugates.stabilizerIso_spec` then yields the
isomorphism of the two representing groups with the prescribed conjugator.
