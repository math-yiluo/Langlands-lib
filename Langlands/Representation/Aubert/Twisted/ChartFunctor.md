# Functors and component operators in connected coordinates

`IndexTwo.ChartFunctor` compares a functor $F$ between full smooth
representation categories with a functor $I$ in coordinates on the two
index-two subgroups. The comparison is a natural isomorphism from
restriction of $F$ to application of $I$ after restriction. The data include
how $I$ transports the outside operator, how this operation preserves
commuting squares and how it agrees with the actual outside action on $F$.

`ChartFunctor.comp` composes two such comparisons. The outside action
commutes through the first change of coordinates by the outer comparison's
component formula. The outer functor then preserves the inner comparison's
commuting square. This accounts for the order of the two maps in the
composite isomorphism.

Given two such functors and a property $P$ on connected coefficients,
`comparison` transfers a natural isomorphism between the two connected
functors on $P$ to one between the restrictions on full coefficients
whose restrictions satisfy $P$. `comparison_component` shows that a
common scalar in the transport square of the connected comparison is
unchanged, by passing the operator through one chart and back through
the other. For a scalar of square one, `lift` applies `signedChartLift`
objectwise and its naturality lemma on every morphism of full coefficients.
The target carries the sign character twist.

This internal functorial argument isolates the composition and restriction
steps used for opposite induction and terminal quotients in the setting of
AGIKMS Appendix B.
