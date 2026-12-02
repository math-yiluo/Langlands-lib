# The limit of the regularized weak intertwining sum

`CommonLeviRegularizedWeakIntertwiningLimitStatement` gives the right-hand limit
at zero of the density-weighted sum of the actual intertwining terms. It uses
the common-Levi hypotheses, section, Levi point and compact lifts governing the
sum. For almost every point \(\omega\) with respect to the actual component
orbit measure, the assertion is
\[
 \lim_{\varepsilon\to0^+}
 \sum_{s\in W}\operatorname{dens}(\omega)\Phi_s(\omega,\varepsilon)
 = \gamma(G\mid M)c(G\mid M)^2
 \sum_{s\in W} E^M_M[({}^\circ c_{P'\mid P}(s,\omega)\psi_\omega)(1,1)](m).
\]
The Lean sum uses `semistandardWeylConjugacySum` for the published quotient
\(W\). The target value uses `sourceWeylScale` and `constantTermWeylOrbit` at
the pair of identities.

Equation (10) of VI.4.1(ii) takes the limit at a regular orbit point. IV.3 (4)
identifies the limiting operator product with \(j(\omega)\) times the normalized
comparison, with the factor \(\gamma(G\mid M)^{-1}\) accounted for in the
comparison normalization. Substitution of
\(\mu(\omega)j(\omega)=\gamma(G\mid M)^2c(G\mid M)^2\) gives the displayed
scalar.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), IV.3 (4) and
VI.4.1(ii), equation (10) and the identification on printed p. 313.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
