# The Harish-Chandra identity limit for cusp forms

The two conclusions are those of Wallach, *Real Reductive Groups I* (1988), Theorem 7.6.1, printed pp. 254–255. Assume inner type and that the zero group is the whole group. If there is no compact Cartan, `cuspidalVanishing` gives vanishing of the entire cusp form. This part applies without connectedness. Its reduction uses evaluation on the identity component and translation to obtain vanishing at every point.

## The compact Cartan and the measure

For the identity limit assume connectedness and fix the compact Cartan and the prescribed Haar measure $\mu$ on the zero group. Choose a positive system $\Delta$ and a list enumerating it without repetition. Write
$$O_f(t)=\int_{{}^0G} f(x^{-1}tx)\,d\mu(x).$$
The cusp condition gives vanishing of the regular split orbital integrals by `CuspidalSplitOrbital`. The compact Cartan smooth extension theorem gives a smooth function $E$ on the Cartan algebra with regular values
$$E(X)=e^{\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)})O_f(\exp X).$$
The quotient measure in the comparison is compatible with $\mu$ and probability Haar measure on the compact Cartan. Consequently integrating the conjugation function over the quotient gives exactly $O_f$, with no additional torus volume. The stationary phase constants absorb the Lie algebra measure normalizations and the reciprocal Weyl order. The compact Cartan orbital evaluation theorem gives the listed coroot derivatives of $E$ at zero as $c_E f(1)$ for a fixed $c_E\ne0$.

## The negative half-sum twist

Put $m=|\Delta|$ and $F=(-1)^m E$. Since $2\rho$ is the sum of the positive roots,
$$\prod_{\alpha\in\Delta}(1-e^{\alpha(X)})=(-1)^m e^{2\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)}).$$
Thus $e^{\rho(X)}F(X)$ has the required regular values with the positive exponentials. `CompactCartanOrbitalDescent` proves that this continuous function descends through the exponential to a continuous function $\varphi$ on the torus. Equality on regular fibers follows from the root characters and extends by continuity. In particular $F(X)=e^{-\rho(X)}\varphi(\exp X)$ everywhere. No value of the raw orbital integral at singular elements is needed.

The constant sign factors out of every directional derivative, including the empty list case. The resulting coefficient $(-1)^m c_E$ is nonzero and independent of $f$. `cuspidalIdentityLimit_of_orbitalEvaluation` combines the conclusions with these normalizations.
