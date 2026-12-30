# Absolute convergence on one cone for the derivative span

`derivedJacquetConvergence` proves `DerivedJacquetConvergence` by retaining the exponent of the estimate for the original functional throughout the shell argument of `ArchimedeanCuspidalConvergence`.

Fix the original Whittaker functional $\omega$. The estimate `exists_norm_dual_zeroLeviPart_inv_le` controls its value on inverse zero-Levi translates by
$$
 C(1+\exp(2\rho(H)))^r \sum_{w\in W}\|d\sigma(w)v\|,
$$
where $H$ is the split coordinate of an opposite radical element, and $W$ is finite. Fix $r$ **before** taking a derived Whittaker functional $\eta$ or a section. The change from $\omega$ to $\eta$ amounts by `DerivedWhittaker.compact_transfer` to changing the vector by a compact conjugate of one continuous endomorphism $T$ of the smooth vectors. The restriction of a smooth section to a compact translate is continuous into this topology, as one sees by evaluating each word derivative. The image of the product of the two compact subgroups under
$$
 (\kappa,k)\mapsto \sigma(k)T\sigma(k^{-1})F(c.\mathrm{long}\,\kappa)
$$
is compact. The sum of norms in the estimate therefore has a finite bound $D$ on that image. Neither $D$ nor $T$ must be uniform in $\eta$.

For the integration, the proof adapts the shell calculation in `ArchimedeanCuspidalConvergence.exists_integrable_integrand`. The measure under the iterated dilation grows at rate $a$, and the split height on the shell of index $j$ is at least $\delta j-B$ with $\delta>0$. Choose $A'=2(|a|+1)/\delta$ and then choose a cone giving decay of order $2r+A'$ in the height. The factor involving $r$ consumes at most the $2r$ part, up to a constant. The resulting bound on the shells has exponential decay rate $A'\delta/2>a$, and the constant includes $D$. The compact core and shell estimates give integrability for each $\eta$ and section on the same cone.
