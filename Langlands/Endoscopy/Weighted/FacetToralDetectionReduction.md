# Recovering a position from a diagonal geometric filtration

`facetToralDetectionReduction` proves the implication
`FacetToralDetectionReductionStatement`. Component separation, the bracket
inequalities, and the volume inequality are its hypotheses.

For `ToralDetection.finite_value`, take a finite Galois intermediate field
containing the given nonzero scalar. The extension valuation is preserved
under the inclusion, and on that field it is an integer divided by the
degree, by `LocalField.algebraicExtensionAddValuation_exists_lattice_value`.
This allows arbitrary denominators.

For `ToralDetection.line_depth`, fix a nonzero vector $Y$ over the separable
closure. Use a finite set generating the integral character lattice and
adjoin the root indices as a disjoint summand. At an index $j$, let $f_j$
be the coordinate of $Y$ and let $w_j$ be zero on the toral generators and
$v(\alpha_j)$ on the roots. Set $\kappa_j=\operatorname{ord}(f_j)+w_j$.
By `PositionDescent.toral_bound_iff` and the root depth formula, $cY$
satisfies the bound at $d$ exactly when
$d\le\operatorname{ord}(c)+\kappa_j$ for all $j$.
If all coordinates vanished, the toral test at infinity would give zero
on every character, and injectivity of the coordinates would give $Y=0$.
Thus one coordinate is nonzero and the finite minimum of the $\kappa_j$
is attained at a nonzero coordinate. Its value $q$ is rational by
`finite_value`. The test becomes $d-q\le\operatorname{ord}(c)$, including
the case $c=0$.

Apply this line calculation to each $\operatorname{Ad}(z)E_a$, which is
nonzero since the adjoint has an inverse and the chart root vector is
nonzero. The resulting values $q_a$ convert the component separation
equivalence to `SubsystemMotion.rootBound C q`. Apply the bracket
hypothesis to this equivalence and the volume hypothesis to its forward
direction. `SubsystemMotion.exists_toral_of_root_inequalities` now gives
a position $w$ evaluating to $q_a$ on each root. Finally
`SubsystemMotion.splitBound_iff_rootBound` identifies its bounds with the
pulled-back filtration at all rational depths.
