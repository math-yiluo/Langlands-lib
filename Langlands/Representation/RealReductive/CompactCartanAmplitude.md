# The compact Cartan amplitude

For a list $L$ enumerating the positive roots, `compactPhaseProduct` is $p(X)=\prod_{\alpha\in L}\operatorname{Im}\alpha(X)$, viewed in the complex numbers. On a compact Cartan each factor is the value of the negative trace form against the corresponding coroot vector, so multiplication by $p$ gives the reflection amplitude.

Near zero the imaginary parts of the finitely many root values lie strictly between $-\pi$ and $\pi$. If $\exp X$ is singular, the discriminant product formula in `CuspidalWeylProducts` gives $\exp(\alpha(X))=1$ for some positive root. Local injectivity of the complex exponential then gives $\alpha(X)=0$. Thus $p(X)=0$ at every such singular point.

The set `compactPhaseDomain` requires this singular vanishing and the regular identity
$$W(X)|D(\exp X)|=\kappa p(X)e^{\rho(X)}\prod_{\alpha>0}(1-e^{-\alpha(X)}).$$
Suppose the smooth compact window $a$ is supported there. With probability Haar measure on the compact Cartan, the compatible quotient integral at $\exp X$ equals the integral over the full zero group. On the regular set the agreement hypothesis on $E$ therefore identifies the weighted Weyl amplitude with $\kappa p(X)a(X)E(X)/|W_{\mathrm{Cartan}}|$, where the denominator is the order of the Cartan Weyl group. At singular points in the support both sides vanish. This proves equality everywhere and integrability of the amplitude.

Assuming the stationary phase and reflection Gaussian identities, apply `compactCartanPhase_limit` to $aE$, which agrees with $E$ near zero when $a$ is one there. Factor the fixed scalar out of the normalized integral. Finiteness of the Cartan Weyl group and nonvanishing of $\kappa$ keep the resulting coefficient nonzero. Dilation differences preserve this limit, and the dimension of the Cartan equals the Lie algebra rank. The coefficient is fixed before choosing $f$ or $E$.
