# Two-block Speh classes from a nonzero packet functional

`twoBlockProfileDifference` acts on `smoothHeightProfiles` by the finite translations of `twoBlockHeckeProfile`. The Laplace multiplier is the difference of the standard Hecke scalar on the two-block line and its prescribed value at $A$.

## Detection on the height profiles

`twoBlockProfile_detection` assumes the continuous Gram bound of `heightProfileFunctional_detection` at $\zeta=1$, with source frequency $2\pi x_0$ and arbitrary real target frequencies. The bound is required when the weighted source evaluation vanishes. The functional must annihilate the ranges of all the profile differences. The Euler majorant for `twoBlockLineEigenvalues` gives a uniform bound on the sum of squared multipliers along the imaginary axis. Outside a null set some multiplier is nonzero, by the null fibre result for the line and injectivity of the tuple of standard Hecke scalars. Thus a nonzero functional forces a nonzero separate coefficient, equality of `twoBlockLineEigenvalues` at one with $A$, and proportionality of the functional to evaluation at one.

## Application to the shifted Gram identity

`twoBlock_speh_of_packet_pairing` takes a complex linear packet map $U$ into an inner product space, a scalar Gram shift with the self-pair pole condition, and a diagonal Gram identity for every smooth compact profile. The identity has the imaginary terms of `blockSwapImaginaryIntegrand` and a single contour weight times the pole numerator at one, with their common normalization. Assume the pairing with a vector $x$ is nonzero on some packet and vanishes on all packets formed with `twoBlockProfileDifference`.

The proof rewrites each imaginary term as `heightAxisDensity`, using target frequency $2\pi x_0 D_{w,0}$ for Weyl index $w$. Integrability follows from the scalar Gram shift. When the source evaluation times the pole numerator vanishes, the entire extra term in the norm formula is zero. Cauchy–Schwarz gives the continuous Gram bound for $f\mapsto\langle x,Uf\rangle$. Detection forces the pole numerator to be nonzero. `blockSwapLineClass_multiset_of_residue` then gives equality of the ranks and exactly the two twists of the first cuspidal class by the Speh characters. The theorem also gives the Satake equality and the formula for the pairing as a scalar multiple of Laplace evaluation.

This implication assumes the diagonal identity and the annihilation property for the packet map. A pairing formula between two different packet maps alone does not establish a diagonal norm identity. The local parameters in the profile differences are supplied as data.
