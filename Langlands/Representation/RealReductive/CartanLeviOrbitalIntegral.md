# Bochner reduction of Cartan orbital integrals

`exists_cartanOrbitalIntegral_levi_reduction` gives the orbital integral identity before the Weyl denominator factors are inserted. The measure normalization is chosen from `exists_lintegral_integral_cartanLeviQuotient` before the test function and orbit parameters. Integrability of the Cartan orbit function and its continuity give Bochner Fubini in the coordinates \(Hmnk\).

At each coset \(Tm\), the coordinate identity for the orbit function and Haar invariance under inversion convert the nilradical integral by the Lang map. Regularity gives a positive Jacobian \(D\) that is invariant under Levi conjugation. In the new coordinates the compact integral is the conjugation average of \(f\). The split coordinate of \(m^{-1}tm\exp(Y)\) is \(Y\), so the nilradical integral of this average equals the constant term slice multiplied by \(\exp(\rho(Y))\). The centralizer equivalence gives the same identity for the orbit functions when both are zero.

The two inner integrals are thus the Levi orbit function multiplied by the nonzero real scalar \(\exp(\rho(Y))/D\). The Fubini integrability conclusion transfers to that Levi orbit function. Integrating the pointwise identity proves the reduction with factor \(c\exp(\rho(Y))/D\).

The group and integral calculations implement Wallach, *Real Reductive Groups I* (1988), Lemma 7.4.9 and 7.4.10 (1), printed pp. 249–250, using the normalized constant term of 7.2.1, printed p. 231.
