# Spherical block-swap kernels for cuspidal presentations

`BlockSwapSphericalParameters` gives the local inputs to the rectangular
spherical kernel at a finite place of a number field where both cuspidal
presentations have Satake spectra. It consists of an order-one uniformizer and
enumerations of the two Satake multisets. For a pair of inducing factors,
take the second presentation from the contragredient of the second factor.
The order-one element of the finite completion and surjectivity of
`Unramified.Eigenvalues.ofTuple` give such data at each common unramified place.
The kernel is invariant under integral matrix translations and uses additive
Haar measure giving the integral matrices volume one.

The uniform Satake power bounds \(q_v^A\) and \(q_v^B\) for the two
presentations give
\[
\lvert\alpha_i\beta_j q_v^{-s}\rvert
  \le q_v^{A+B-\operatorname{Re}(s)} < 1
\]
when \(\operatorname{Re}(s)>A+B\). The bound is independent of the place,
uniformizer and enumerations. On this half-plane,
`exists_localBlockSwapSphericalFactors` applies the finite-place spherical
integral formula and rewrites the tuple multisets using the two
presentations. The resulting integrals give the ratio of
`partialEulerFactor` at \(s\) and \(s+1\) at each place outside a common
exceptional set.

This specializes the unramified pair factor in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, pp. 606–607, to the Satake spectra of
cuspidal presentations.
