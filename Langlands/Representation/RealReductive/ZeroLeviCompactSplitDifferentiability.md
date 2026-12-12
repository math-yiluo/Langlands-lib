# Differentiability from compact and split directions on the zero Levi

`zeroLeviCompactSplitCOne` gives continuous Fréchet differentiability
in exponential coordinates about an open split point of the zero Levi.
It applies to images of a compact-equivariant linear map from the
compact translate space of a smooth compact-bifinite function, when
all the images are continuously differentiable in the open split
chamber.

The local Cartan factorization expresses nearby points using two
compact exponential variables and one split variable. Finitely many
point evaluations identify the ambient compact translate space with
a complex coordinate space. In those coordinates the two compact
translations have smooth parameter dependence. Equivariance transfers
the resulting finite linear combination to the zero Levi and the chain
rule gives the derivative there.

`ZeroLeviCompactSplitDerivativeLimitStatement` uses the same local expression
for an entire family of compact-equivariant maps. At a fixed open split
point, the product and chain rules express each derivative as a finite sum
of derivatives of the split restrictions and values of those restrictions.
The coefficients in the sum depend only on the ambient compact action and
the local coordinates. Pointwise convergence of split values and of
directional derivatives therefore implies convergence of the derivatives
in every direction in the zero Levi's exponential coordinates.
