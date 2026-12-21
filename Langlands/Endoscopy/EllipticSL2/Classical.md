# Classical factors for the elliptic torus of SL₂

Use $E=F(\eta)$, $\eta^2=d$ nonsquare over a field of characteristic zero. Write $z=a+b\eta\in E^1$ and let $\delta\in\mathrm{SL}_2(F)$. Matching requires $b\ne0$ and equal traces. The reference embedding is $M_d$ from `Matrix`. Take $s,t\in F^\times$. The positive root is $2$, the $a$-datum is $2\eta s$, and the upper root vector is scaled by $t$.

## The individual terms

Follow Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, pp. 68–70, Proposition 3.28 and Example 3.37 (pp. 74–75). At a matching pair `pinnedClassical` takes the product
$$
 \kappa(4dst)\,\chi\left(\frac{z^2-1}{2\eta s}\right)\theta(z)\,\mathrm{classSign}(z,\delta).
$$
It is zero away from matching pairs. The first argument $4dst$ comes from the diagonal entry $(2\eta s)t(2\eta)$ in `splittingTerm_eq`. The relative term uses the sign of $\delta_{12}/b$ in the matrix coordinates of `Local`. This specializes the sign convention of Kaletha, *Covers of reductive groups and functoriality*, (4.2.1), pp. 61–62, where inversion on the two sign contributions has no effect. As on p. 62, we omit $\Delta_{IV}$ when orbital integrals include the Weyl discriminant. The comparison of the matrix signs to cohomological pairings is separate.

`rootRatio_eq` uses $z\bar z=1$ and $z-\bar z=2\eta b$ to evaluate the argument of $\Delta_{II}$ as $(b/s)z$. This proves that it is a unit on the regular locus. Assume `IsChi d χ` and $\chi(x)^2\theta(x/\bar x)=1$ for every $x\in E^\times$. By `IsChi.comparison_iff` in `Chi`, $\theta$ is the inverse of $\chi|_{E^1}$. Hence `deltaII_mul_comparison` gives $\kappa(b/s)$. This uses the restriction equation explicitly and needs no construction of a Weil parameter.

## Changing choices

Under `LocalClasses d`, `normWeight_splitting` reduces $\kappa(4dst)$ to $\kappa(-1)\kappa(s)\kappa(t)$. Thus `pinnedClassical_eq` gives the value
$$
 \kappa(-1)\kappa(t)\kappa(b)\,\mathrm{classSign}(z,\delta).
$$
`pinnedClassical_change` allows both auxiliary characters and $s$ to change, and gives the multiplier $\kappa(u)$ for $t\mapsto ut$.

`whittakerClassical` multiplies by $L^{-1}$ as in Example 3.37 for the virtual character $1-\kappa$. `whittakerClassical_rescale` proves invariance under simultaneous changes $t\mapsto ut$ and $L\mapsto\kappa(u)L$. For $L^2=\kappa(-1)$, `whittakerClassical_mul_rootFactor` proves that including $\Delta_{IV}=\sqrt{v(\operatorname{tr}(\delta)^2-4)}$ gives exactly $\kappa(t)$ times `factor v L z δ` for all pairs. Here $v$ is a real-valued absolute value. These are scalar identities. The construction of the local constant and its transformation under changing the additive character are outside them.
