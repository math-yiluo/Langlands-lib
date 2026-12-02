# Root factors for the regularized weak intertwining terms

`CommonLeviRegularizedWeakPoleDataStatement` gives local pole-clearing data on
the actual orbit. It uses the common-Levi hypotheses, sections and compact Weyl
lifts of `CommonLeviRegularizedWeakLocalFactorizationStatement` that concern
the component density and the intertwining terms. Write \(\Phi_s\) for
`commonLeviRegularizedWeakIntertwiningTerm` at the lift indexed by \(s\in W\),
and let \(\eta\) denote the orbit measure.

At every \(\omega_0\) there are a neighbourhood \(N_0\), a number
\(\varepsilon_0>0\), finitely many root factors indexed by \(j\in\mathrm{Fin}\,r\),
natural exponents \(e_j\), and a real constant \(B\). The complex functions
\(f_{s,j}\) and \(g_s\) are jointly continuous on
\(N_0\times[0,\varepsilon_0)\), and \(h\) is continuous on \(N_0\). On this
neighbourhood \(f_{s,j}(\omega,0)=\ell_j(\omega)\), and for all
\(0<\varepsilon<\varepsilon_0\) the factors satisfy
\[
 |\ell_j(\omega)|\le B|f_{s,j}(\omega,\varepsilon)|.
\]
For \(\eta\)-almost every \(\omega\) in the neighbourhood, every \(\ell_j(\omega)\)
is nonzero and the actual component density is
\[
 \operatorname{dens}(\omega) = h(\omega)\prod_j \ell_j(\omega)^{2e_j}.
\]
For the same \(\omega\), each lift, and every \(0<\varepsilon<\varepsilon_0\),
\[
 g_s(\omega,\varepsilon)=
 \left(\prod_j (\ell_j(\omega) f_{s,j}(\omega,\varepsilon))^{e_j}\right)
 \Phi_s(\omega,\varepsilon).
\]

The data reflect the density zero orders and matching operator pole orders on
p. 312 of VI.4.1(ii). In logarithmic coordinates the source uses
\(\ell_j=\langle\lambda,\check\alpha_j\rangle\),
\(f_{s,j}=\langle\lambda+2\varepsilon s^{-1}\rho,\check\alpha_j\rangle\),
and \(e_j=n(\alpha_j)/2\). The bound on p. 313 follows from the imaginary
parameter and real shift. The statement also allows corresponding
multiplicative factors on the character torus.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), VI.4.1(ii), printed
pp. 311–313.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
