# Coordinate derivatives and multipliers on distribution tests

For real smooth compactly supported tests in a finite-dimensional
real normed vector space, `directionalDerivativeOnTests` and
`linearMultiplierOnTests` are continuous test operators, linear
in the direction \(v\) and in the linear form \(\ell\), respectively.
They send a test to its derivative \(D_v f\) or its product \(M_\ell f\)
with \(\ell\). Each output has support contained in the input support.

Directional derivatives commute by symmetry of the second derivative.
Linear multipliers commute by commutativity of scalar multiplication.
The product derivative gives \(D_v M_\ell-M_\ell D_v=\ell(v)\,1\).
In a finite basis \(b_i\) with coordinates \(\ell_i\), the divergence-corrected
test derivative of a linear field \(A\) is
\(-\sum_i M_{\ell_i\circ A}D_{b_i}-\operatorname{tr}(A)\,1\).
Its commutator with \(D_v\) is \(D_{Av}\), and its commutator with
\(M_\ell\) is \(-M_{\ell\circ A}\).
These identities give the coordinate calculation underlying the
quadratic multiplication and second-order operators in Nolan R. Wallach,
*Real Reductive Groups I*, §8.3.8.
