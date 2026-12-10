# The scalar weight of an absolutely irreducible algebraic coefficient

The splitting chart in `IsRegularHighestWeight` gives a torus eigenvector with
matrix weights \(\mu_{ij}\) and multiplier exponent \(m\). A scalar \(t\) has all
diagonal entries equal to \(t\) and multiplier \(t^2\). Its action on that vector
is by \(t^{2m+\sum_{ij}\mu_{ij}}\).

`exists_rationalAction_scalarWeight` descends the resulting eigenvalue through
the characteristic polynomial of the action on the coefficient field. It
extends the resulting eigenspace to the algebraic closure, where centrality of
the scalar makes it invariant under the entire similitude group. Absolute
irreducibility makes the nonzero eigenspace equal to the full coefficient
space. Injectivity of tensoring a vector with \(1\) gives the scalar action
over the coefficient field. This supplies the integral weight hypothesis
used by the purity argument in Kottwitz (1992), p. 657 and §5.
