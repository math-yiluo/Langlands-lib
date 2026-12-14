# Testing the diagonal image at Levi parameters

`RealDiagonalFiberImageStatement` gives sufficient conditions for `RealExteriorDiagonalImage` in the two-block model. Fix distinct exhaustive block indices \(p,q\) and the coefficient representation of a translation frame. Suppose each target block embeds equivariantly for its compact group into the given block tensored with a finite coefficient, via maps \(i,j\). Suppose also that the product of those coefficients embeds via \(k\) into the ambient coefficient, equivariantly for the compact Levi and with image killed by the first block direction. Write \(c\) for `realDiagonalAttach` using \(k\).

Given a support list enumerable by the ambient positions, impose two conditions for each Levi parameter with this total normalized support. Each condition asks for a Levi central element with nonzero character value at that parameter.

1. The first element sends the full diagonal tensor into the range of \(c\).
2. The second sends that range into the range of \(c\circ(i\otimes j)\).

The elements can vary with the parameter. These conditions concern the action of the enveloping algebra through `realDiagonalTensorAction`.

The proof combines `realDiagonalCenterFiber`, `realDiagonalCenterSeparation_image` and the tensor identification in `RealDiagonalFactorImage`. Use the identity pairing for the ambient character. The fiber criterion converts the restriction equality into the required multiset equality. At each parameter the product, with the second operator acting last, has nonzero value and sends the whole tensor into the final range. Separation on the whole tensor now supplies one ambient central element of character value one. The equivalence `realDiagonalTensorEquiv` transports the action, and `separated_range` identifies the final range with the transported image of `realLeviTensorInjection`. The injection, compact equivariance and degree conditions follow from the corresponding tensor injection lemmas.
