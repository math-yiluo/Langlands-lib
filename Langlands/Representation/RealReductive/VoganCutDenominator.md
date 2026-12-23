# Denominators from compact Cartan weights

A root vector in the Lie algebra of a cut gives a weight denominator when its root is nonzero on some compact Cartan direction. The character `inverseRoot` is the reciprocal of the root character restricted to the compact Cartan. This sign is fixed by the convention for the sequence action, which asks that the character cancel the adjoint action on the chosen vector.

`Cut.exists_denominator` applies `WeightDenominator.ofWeight` to the geometric inclusion in the ambient pair. Both maps of the inclusion are injective. The compact root character is continuous, and the nonzero Lie weight supplies nilpotence of the adjoint operator. `root_denominator` applies this construction to a root vector $Y$.

When the cut also contains the root transformed by the Cartan involution, the vector $Y+\theta Y$ has the same compact group and Lie weights as $Y$. If nonzero, it yields a denominator with an additional property. Its image belongs to the complexified compact Lie algebra, so `nilOnTests_of_compact` gives local nilpotence on every ambient test module by the compact weight calculation. This is `compact_denominator`.

Finally `separates` uses a compact one-parameter subgroup in the smaller cut. If its infinitesimal action on the coefficient module is scalar and the complementary root is nonzero on its velocity, the required tangent direction exists. These internal constructions supply the denominator and separation hypotheses of the hyperplane argument.
