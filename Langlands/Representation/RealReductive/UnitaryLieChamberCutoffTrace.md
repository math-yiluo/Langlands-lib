# Quadratic radial expression for the chamber cutoff transform

The function `unitaryLieChamberCutoffTraceFunction` evaluates the
chamber cutoff transform at \(\ell_Y(X)=-\sum_i\operatorname{Re}
\operatorname{tr}(Y_iX_i)\), with \(Y\) in the product matrix algebra.
The set `unitaryLiePositiveTraceParameters` consists of matrices for
which \(\ell_Y\) is uniformly positive on the positive cone. This set
is open by continuity of the trace parametrization, and it is stable
under conjugation by equivariance of that parametrization.

For an ordered chamber meeting the positive angle cone, the cutoff
transform in the trace parameter is conjugation invariant and smooth
on this open set. At a regular imaginary diagonal in the set,
`unitaryAngleLaplacian_weightedCutoffTrace` identifies the angle
Laplacian of the Vandermonde times the diagonal restriction with the
Vandermonde times the ambient negative-trace Laplacian. This applies the
quadratic radial expression for smooth conjugation-invariant functions
and uses harmonicity of the Vandermonde.
