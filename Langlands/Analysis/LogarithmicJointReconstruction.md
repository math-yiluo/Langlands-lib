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
