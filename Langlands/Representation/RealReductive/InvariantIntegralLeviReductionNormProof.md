# Proof of the nonnegative Levi reduction formula

`invariantIntegralLeviReductionNorm` proves `InvariantIntegralLeviReductionNormStatement` with both universe parameters free. It obtains a finite positive measure constant \(C\) from `exists_lintegral_integral_cartanLeviQuotient` and chooses \(c=C.\mathrm{toReal}\). The norm of the continuous descended orbit function is measurable, so the quotient integral is \(C\) times the iterated integral in Levi coordinates.

For a representative \(m\) of each Levi coset, `centralizingOrbitFunction_cartanLeviQuotientMap` compares the two orbit functions at the compact and nilradical variables related by inversion and the Lang map. Inversion preserves both Haar measures. The root character hypothesis gives an injective nilradical Lang differential, and conjugation by \(m\) preserves the differential's injectivity and Jacobian. The nilradical substitution for lower integrals therefore equates the integral of the Levi orbit norms with the corresponding coordinate integral times the fixed Jacobian \(J\).

Pulling \(J\) out of the remaining lower integral and using \(\operatorname{ofReal}(c/J)J=C\) yields the formula in extended nonnegative reals. The group calculation and Jacobian follow Wallach, *Real Reductive Groups I* (1988), Lemma 7.4.9 and 7.4.10 (1), printed pp. 249–250.
