# Infinitesimal inducing characters

The derivative at the identity of a block determinant is the trace of the block tangent. The proof computes this derivative on the affine line through the identity using the linear coefficient of the determinant polynomial and transfers it to the given smooth curve by the chain rule.

The derivative of the norm at \(1\) is the real part. Taking the local-field absolute value scales this derivative by \(\dim_{\mathbb R}F\). The chain rule for the complex power then gives the block contribution to `hasDerivAt_inducingCharacter_leviExpCurve`. The product rule combines these contributions, since each factor is \(1\) at the identity.
