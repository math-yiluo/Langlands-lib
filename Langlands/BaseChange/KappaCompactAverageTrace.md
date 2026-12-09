# Twisted traces under compact averaging

Let \(F\) be a nonarchimedean local field, \(G=\mathrm{GL}_n(F)\), and \(K=\mathrm{GL}_n(\mathcal O_F)\). Let \(\kappa:F^\times\to\mathrm U(1)\) be continuous, and write \(\chi=\kappa\circ\det\). `KappaCompactAverageTraceStatement` gives equality of the twisted traces of a Schwartz–Bruhat test \(f\) and its average \(g\mapsto\int_K\chi(k)f(k^{-1}gk)\,dk\). The representation is complex and admissible, and the twist satisfies \(\rho(g)A=\chi(g)A\rho(g)\) with \(A\ne 0\). The Haar measure on \(G\) is arbitrary and the Haar measure on \(K\) has mass one.

The proof expands the weighted kernel on \(G\times K\) into finitely many tensors of Schwartz–Bruhat functions. The compactly supported scalar factors are integrable. Linearity and integration of the finite sum allow the distribution to be applied to each fixed-\(k\) slice before integration. `twistedDistribution_kappaConjugation` supplies the scalar \(\chi(k^{-1})\) and the ambient modular factor for conjugation by \(k^{-1}\). The modular factor is one on the compact subgroup, and \(\chi(k)\chi(k^{-1})=1\). The resulting integrand is the constant twisted trace of \(f\).

`kappaCompactAverage_cutoff` follows by evaluating the average at each \(g\). If the clopen set is invariant under conjugation by \(K\), its indicator at \(k^{-1}gk\) has the same value as at \(g\).

This is the compact averaging calculation for the determinant-weighted constant term used with the alternating trace formula in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires* (1991), III.2, pp. 859–860. The determinant convention is the covariance of Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)* (1995), §3.9.
