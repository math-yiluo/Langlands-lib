# From the geometric Weyl correction to the action comparison

`descentWeylComparison` proves `DescentWeylComparisonStatement`, following the change of lift in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 864–866. The lift, the geometric correction and the action identity (11) are hypotheses.

## Two torus calculations

Let $b$ denote the original lift in $H$, $t$ the geometric cochain `adjuster` and $\beta=\mathrm{push}(b)$ the ambient torus cochain. The differential $\partial b$ is geometric in $H$ by the relative cocycle hypothesis. Stability of the geometric subgroup gives the same for $\partial t$. Since $H$ is commutative, $\partial(tb)=\partial t\,\partial b$ is geometric there. Equivariance gives $\partial\beta=\mathrm{push}(\partial b)\in\ker(\mathrm{proj})$ in the ambient torus. These are separate calculations, so `push` may have a kernel.

The cochain `P.β` in the covering centralizer is $\mathrm{tor}(tb)$. Write $\partial_\sigma g=g\sigma(g)^{-1}$. By the commuting square and $A_\sigma=\beta_\sigma/V_\sigma$ from (10),

$$
\begin{aligned}
u_\sigma &= j(\mathrm{tor}(t_\sigma))\,\mathrm{inc}(\beta_\sigma)\,\partial_\sigma g\\
&=j(\mathrm{tor}(t_\sigma))\,\mathrm{inc}(A_\sigma)\,\mathrm{base}_\sigma.
\end{aligned}
$$

Here $\mathrm{base}_\sigma=\mathrm{inc}(V_\sigma)\partial_\sigma g$ is geometric by hypothesis. The first factor is geometric by `WeylData.geo` and `Points`, and the second by $A_\sigma\in\ker(\mathrm{proj})$ and `WeylData.geoAmbient`.

## The comparison

Put $c_\sigma=x\sigma(x)^{-1}$. Conjugating both sides of (11) by $j(c_\sigma)^{-1}$ gives (12), with conjugator $j(c_\sigma)^{-1}u_\sigma$. Finally, `WeylData.action` rewrites conjugation of $\sigma(\mathrm{tor}(h))$ by $c_\sigma$ as $\mathrm{tor}(\sigma(h))$. The twisted differential in `DescentPrimitive.Comparison` is therefore $\mathrm{tor}(\partial(tb))$, which is geometric by the calculation in $H$.
