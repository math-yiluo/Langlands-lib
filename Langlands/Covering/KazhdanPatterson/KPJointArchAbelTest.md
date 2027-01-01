# Compact archimedean weighted tests on the diagonal torus

Write $T$ for `ordinaryDiagonal`, $J$ for `archTorusWeight`, and $D$ for
`diagonalDegree`, the logarithm of the idelic norm of the first diagonal
entry. For a continuous compactly supported family $a(z,p)$ on the torus
times the additive and compact coordinates, and a continuous map $y:T\to T$,
`archAbelFamily` is the compactly supported continuous test

$$ z\longmapsto e^{D(z)}\int J(y(z))(p) a(z,p)\,d(\rho\times\kappa)(p). $$

Here $\rho$ is additive Haar measure and $\kappa$ is a finite measure on
`jordanCompact`. The degree factor normalizes translations by the first
diagonal component. It is one at rational diagonals by the product formula.

Continuity follows from `continuous_archTorusWeight_integral`. The test is
supported in the projection of the support of the family to $T$. For each
fixed $z$ the slice is supported in the other compact projection, so
`integrable_archTorusWeight` applies. These arguments allow the logarithmic
singularity in the additive variable.

* `ordinaryArchAbelTest` takes the kernel `splitAbelKernel` and $y(z)=z$.
* `coverArchAbelTest` takes `splitCoverAbelKernel` and $y(z)=z^n$. Its
  triangular kernel is still evaluated at the root $z$.

Their joint support bounds follow from `compact_splitAbelKernel` and
`compact_splitCoverAbelKernel` respectively. `archAbelDifference` is $n$
times the first test minus the second, with the same weights as the
ordinary and covering terms of the signed diagonal sum.
`archAbelDifference_rational` evaluates it at an ordered rational pair,
using `rationalDiagonal_pow` to put the second weight at the powered pair.
