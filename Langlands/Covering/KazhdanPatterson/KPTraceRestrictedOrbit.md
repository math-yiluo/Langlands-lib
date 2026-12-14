# Restricted products on a regular power orbit

This module combines the local power calculation with `kpTraceOrbitProducts.of_weyl` and `kpTraceOrbitProducts.integral_eq` to give a sufficient condition for the orbital equality in `kpTrace_finite_comparison` at a single rational element.

## Local descent

For a central extension with coefficients killed by $n$, take a lift $z$ of $x^n$. The function `kpTraceCoverOrbit` uses the chosen representative of a coset of the centralizer of $x$, exactly as in `coverOrbitalIntegral`. The lemma `kpTraceCoverOrbit_mk` evaluates this function using any lift $g$ of any representative. Indeed, $z s(x)^{-n}$ is central, and conjugation takes $s(x)^n$ to the canonical power lift of the conjugate of $x$. The latter conjugate only depends on the coset, by the ordinary orbit function with the identity as test function.

## Adelic equality

`kpTrace_restricted_orbit` assumes a rational element $x$ with both $x$ and $x^n$ regular semisimple, goodness of the split lift of the power, and a restricted representative $z$ of that lift. The two global tests pull back to restricted products under the norm-one projection and the covering quotient map. At the unselected places they have the stated integral unit factors and satisfy `kpTraceTailAgreement`. The selected set includes all infinite places and the finite Weyl supports of both elements. At each selected place one assumes equality of the Weyl-weighted orbital integrals for every regular right invariant measure on the quotient by the centralizer of the root.

The norm-one projection respects conjugation and fixes the rational point. On the covering side, lift the adelic conjugator and evaluate `kpTraceProjectedOrbit_mk`. The restricted product calculation of `KPTraceTailProduct` gives the same complementary indicator on both sides. Local descent supplies the remaining selected factors. The product formula cancels their Weyl weights, and the adelic integral criterion gives equality for the orbital measure in each compatible system of geometric measures. This argument assumes the local integral identities, including at the selected places carrying unit factors.
