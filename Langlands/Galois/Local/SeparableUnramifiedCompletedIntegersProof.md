# Comparing the adic and metric constructions

`completedIntegers` proves `CompletedIntegersStatement` using `Langlands.AdicUnitBall.comparison`. Write \(E\) for the inertia fixed field and \(L\) for its metric completion.

The norm of the image of \(a\in\mathcal O_E\) in \(L\) is the original real valuation of \(a\). A uniformizer \(\pi\) of \(F\) still generates the maximal ideal of \(\mathcal O_E\) by `maximalIdeal_before_eq_span_uniformizer`. Its norm lies strictly between zero and one. The description of a principal ideal in a valuation ring then identifies membership in \((\pi)^n\) with the bound \(\lVert a\rVert\leq\lVert\pi\rVert^n\). To approximate a point of the closed unit ball to within \(\varepsilon\), take a point of \(E\) at distance less than \(\min(\varepsilon,1)\). The ultrametric inequality ensures integrality.

The comparison theorem gives an injective ring homomorphism \(g\) from the adic completion into \(L\), with image the unit ball. Restricting the codomain to the valuation ring gives a bijection which respects the base integers by the formula for \(g\) on \(\mathcal O_E\). Any other algebra isomorphism with this formula induces the same bounded extension into \(L\), hence is equal to this one.

For each unramified automorphism \(\sigma\), compose \(g\) on the source with `integerAut` and on the target with the inverse of `completedFieldAut`. The composite agrees with \(g\) on \(\mathcal O_E\) by the two formulas for the action on the original integers. Its values have norm at most one since the field action is isometric. Uniqueness of the bounded extension gives the asserted equivariance.
