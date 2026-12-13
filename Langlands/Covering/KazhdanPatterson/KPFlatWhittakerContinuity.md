# Holomorphy of convergent Eisenstein Whittaker coefficients

For a flat family through a Kazhdan–Patterson inducing section,
`differentiableOn_borelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily`
proves holomorphy, and hence continuity, of the Whittaker coefficient in the
same convergence region as the Eisenstein series.

The proof applies the vertex bounds from `KPEisensteinFlatHolomorphy`. Around
each parameter in the convergence region, choose a ball whose real box vertices
also lie in that region. On any compact set of evaluation points, the sum of
the summable majorants at the vertices bounds the Eisenstein series uniformly
in the ball. The domain integral lemma in `KPEisensteinWhittakerUniformReduction`
then gives holomorphy of the integral over the unipotent fundamental domain.
Continuity in the group variable and rational invariance identify this
integral with the Whittaker coefficient.

This is a consequence of the compact-uniform convergence in Kazhdan and
Patterson, *Metaplectic forms*, §II.1, used for the convergent Whittaker
expression in §II.3.
