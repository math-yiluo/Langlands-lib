# Joint logarithmic reconstruction at boundary parameters

`logarithmicJointPolynomialReconstruction` evaluates the interpolant at the active weight for each listed central weight and extends the family by zero elsewhere.

Consider an absolutely convergent exponential series in the active frequencies.
For each frequency, its amplitude is continuous in an auxiliary parameter.
On a dense subset of the parameter domain, assume each amplitude is a finite
exponential polynomial in the joint coordinates, with fixed central
frequencies and uniformly bounded degree. The active coordinates appear in
these polynomials. Their exponential factors are already part of the active
series.

The theorem `exists_logarithmicJointReconstruction` chooses finitely many
real interpolation nodes and reconstructs each joint polynomial as a linear
combination of amplitude samples. Interpolation recovers the original
polynomials on the dense subset. Continuity extends their finite
representation to the parameter domain. Evaluating the reconstructed
polynomial at every real joint coordinate also extends its vanishing outside
the given frequency support.

For active coordinates below the interpolation nodes, the integer-shift
cover bounds the ratios between the active exponential factors at a point
and at the nodes. This gives absolute summability over both frequencies from
summability of the samples. Summing over the finite central fibers and
reindexing by the joint frequencies recovers the original sum.

This interpolation and summability argument supplies the boundary-parameter
step for the standard-face regrouping in Casselman and Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations*, Duke
Mathematical Journal 49 (1982), §6.

`exists_logarithmicJointReconstructionWithBounds` also carries summable
majorants on compact parameter sets from the active series to the joint
series. Each joint term is continuous in the parameter. On a nonempty
compact set, maximize each term norm separately. It suffices to prove
summability when the parameter can depend on the weight. Fix one of the
finitely many central frequencies. The parameter now depends only on
the active frequency. The bounds on the active series still give
absolute summability at each interpolation point for this choice of
parameters. Apply the reconstruction estimate to these selected values,
restrict to the chosen central frequency, and combine the finite family
of sums. Outside the central spectrum the terms vanish.
