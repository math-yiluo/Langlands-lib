# An integral representative of the reference words

This is a criterion for evaluating the continuous cup of a pair of reference words. It develops the integral calculation motivated by the hyperspecial normalization in Mœglin–Waldspurger I.6.3 (13), p. 164. It assumes a period chart, the specified phase and weights, locally extendible reference data and triviality of all four normalizer words on the reference action.

`WordPair.IntegralChart` uses a subgroup of the geometric adjoint ambient group. Membership on each simple root parametrization is given by the valuation ring, and conjugation by an adjoint torus element scales the parameter by the corresponding root. The projection agrees with the one in the period chart. The subgroup contains the initial adjoint point and is preserved by the twisting automorphism. Applying conjugation to parameter one for an element in this subgroup and for its inverse bounds the two inverse root values by one, so they are units.

`IntegralChart.Lift` specifies a torus translate of the geometric representative which is inertia fixed and whose adjoint projection belongs to the subgroup, with admissible translated cochain and preservation of projected integrality under Frobenius. The translated normalizer ratio is one on inertia. At Frobenius its projection belongs to the subgroup, as does the translated twisted point. This gives both simple root tests using the same translate.

`DualInertia` requires the dual action to fix both root groups of a generating family of rank one maps on inertia, and the dual cover to be equivariant on simple coroots. The normalizer formula gives the trivial dual cochain on inertia. Generation and equivariance give trivial actions on the dual complex. Divisibility and uniqueness of lifts through the exponential give triviality on the two logarithm groups.

`IntegralChart.Lift.scalar` combines the unramified and integral tests, using the continuous unit norm result after translation. It concludes that the arithmetic scalar of the original reference pair is one. Existence of the integral representative and the root subgroup data is a hypothesis.
