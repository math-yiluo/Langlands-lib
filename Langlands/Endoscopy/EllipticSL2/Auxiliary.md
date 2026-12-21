# The auxiliary torus and the elliptic SL₂ root cover

Let $E/F$ be the quadratic field of the elliptic SL₂ example and $T=E^1$. We work on points, using the induced torus with points $H_1=E^\times$ and map $h(y)=y/\bar y$ to $T$. In characteristic zero `hilbertMap_surjective` and `hilbertMap_eq_one_iff` give surjectivity and scalar kernel $Z_1=F^\times$. Use the projection $\pi$ of `rootCover` to $T$. The subgroup `auxiliaryPullback` is the fibre product
$$
 P=\{(y,p)\in E^\times\times\text{rootCover}\mid h(y)=\pi(p)\}.
$$
The following group calculations specialize the comparison pattern of Kaletha, *Covers of reductive groups and functoriality*, Proposition 4.5.1 and Remark 4.5.2 (pp. 65–67) and the passage between functions in §4.7 (pp. 69–70), to the root cover with its explicit section. Use the coordinates of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37 (pp. 74–75).

## Character and function spaces

Write $e(p)$ for `liftSign` under `LocalClasses d`. For an auxiliary character $\rho:E^\times\to\mathbb C^\times$, define
$$
 \mu(y,p)=e(p)\rho(y),\qquad \lambda_1=(\rho|_{F^\times})^{-1}.
$$
`auxiliaryMu_center` gives $\mu(u,1)=\lambda_1(u)^{-1}$ for scalars. On the kernel of projection to $H_1$ the character is genuine by `auxiliaryMu_kernel`. Its value on the section $y\mapsto(y,(h(y),[h(y)]))$ is $\rho(y)$. Every point is a product of a section value and a kernel element, proving uniqueness given genuineness and this section restriction. The choice of $\rho$ parametrizes all such characters.

`auxiliarySpace ρ` consists of complex functions on $E^\times$ transforming under scalars by $\lambda_1^{-1}$. `auxiliaryLift` sends an ordinary torus function $g$ to $y\mapsto g(h(y))\rho(y)$. It is injective by surjectivity of $h$ and nonvanishing of $\rho$. For surjectivity, divide by $\rho$ and evaluate on a chosen lift. Two lifts differ by a scalar, so the quotient has the same value on each. Composing the resulting linear equivalence with restriction to the root section yields `auxiliaryComparison`. For every genuine function $f$ on the root cover and $(y,p)\in P$, its image satisfies
$$
 f_1(y)=f(p)\mu(y,p).
$$
Indeed, both $f$ and $\mu$ contribute $e(p)$ relative to the section, and $e(p)^2=1$. This proves independence of the lift. These are spaces of all functions with the stated transformation laws. Smoothness and compact support modulo the centre require separate hypotheses.

## Comparison of factors

Assume `IsChi d χ` and $\chi(x)^2\theta(h(x))=1$ on extension units. Then `auxiliaryMu_rootChi` writes $\mu(y,p)$ as $\chi_T(p)\theta(h(y))\rho(y)$ by the character comparison in `Genuine`. The auxiliary factor `pinnedAuxiliary` is the classical factor pulled back along $h$ and twisted by $\rho$. By `pinnedRoot_comparison`, `pinnedAuxiliary_comparison` proves for any pair of lifts in $P$ that
$$
 \Delta_1[\mathrm{pin}](y,\delta)=\Delta_{\mathrm{root}}[\mathrm{pin}](p,\delta)\mu(y,p).
$$
`whittakerAuxiliary_comparison` multiplies both sides by the same $L^{-1}$. The discriminant remains separate in each formula. These identities use the explicit root cover and the chosen section restriction $\rho$. The identification with the natural endoscopic cover and the determination of $\rho$ from an auxiliary L-embedding are additional mathematical inputs to interpreting the formulas in that setting.
