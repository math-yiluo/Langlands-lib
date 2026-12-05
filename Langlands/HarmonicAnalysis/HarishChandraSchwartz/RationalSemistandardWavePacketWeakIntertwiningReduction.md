# The reduction of the intertwining expansion to equation (6) and convergence

`CommonLeviRegularizedWeakIntertwiningReductionStatement` is the implication
from the two propositions of `RationalSemistandardWavePacketWeakIntertwiningInputs`

1. `CommonLeviWeakTermIntertwiningExpansionStatement`, the pointwise Weyl
   expansion (6) of the weak term at almost every orbit point,
2. `CommonLeviRegularizedFullDomainStatement`, membership of the regularized
   parameter \(z_g\delta_{\bar P'}^{\varepsilon}\) in the full convergence domain
   of the standard integral from \(\bar P'\) to \(P'\) (Proposition IV.2.1),

to `CommonLeviRegularizedWeakIntertwiningExpansionStatement`, in the same ambient
context.

The mathematical reduction is the last step of Waldspurger's argument for (9).
Fix an orbit point \(\omega\) in the conull set given by (6) and \(\varepsilon>0\).
The inner integral is the integral over \(U'\) of
\(\delta_{\bar P'}(m_{\bar P'}(u))^{\varepsilon}\) times the component density
times the weak term. By (6) it is the density times the sum over \(s\) of the
integrals of \(\delta_{\bar P'}(m_{\bar P'}(u))^{\varepsilon}\) times the
density-free summands, provided each of these integrals converges.

In the summand of \(s\), the factor \(\delta_{\bar P'}(m_{\bar P'}(u))^{\varepsilon}\)
times the value \(e_s(u)\) at \(u\in U'\) of an induced vector \(e_s\) of
\(B_g\otimes z_g\) is the value at \(u\) of the vector of the induction twisted
by \(\delta_{\bar P'}^{\varepsilon}\) that has the same restriction to \(K\).
The summand applies the dual value \(\check e'_s\) to \(B_g(m)\,e_s(u)\), so the
Levi action at \(m\) is part of the functional applied to \(e_s(u)\). By the
convergence statement, the integral over \(U'\) of \(\delta_{\bar P'}^{\varepsilon}\)
times this scalar converges absolutely. It equals the same functional, the dual
value \(\check e'_s\) after the action of \(m\), applied to the identity value
\(\bigl(J_{P'|\bar P'}(z_g\delta_{\bar P'}^{\varepsilon})e_s\bigr)(1)\) of the
standard intertwining integral at the regularized parameter. With the factor
\(\gamma^{-1}\) of the summand, this is the density-free regularized weak
intertwining term `commonLeviRegularizedWeakIntertwiningTerm` of \(s\), as in
(9). Summing the finitely many Weyl summands, each multiplied by the component
density, gives the expansion of the inner integral.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003): Proposition IV.2.1,
printed p. 284; VI.4.1(ii), printed pp. 310–312, equations (6), (7) and (9).
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
