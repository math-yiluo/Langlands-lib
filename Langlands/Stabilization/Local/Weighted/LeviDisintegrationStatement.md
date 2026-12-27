# Weighted orbital integration through the rational Levi

`LeviDisintegrationLaws` is a change of variables in the point formula of Mœglin–Waldspurger, volume 1, II.1.2, pp. 185–186. It supplies the quotient integral used in the argument for II.1.7(4), p. 199. The statement applies to the common centralizer integral `perturbedJ` at parameter one, with any of the intermediate weights $v_l$. Identifying the bottom term with the equisingular integral uses the separate recovery theorem.

Write $Z$ for the rational points of the neutral centralizer of $p$ in $M$, and $i$ for the inclusion in $G$. Use the same Haar measure on $Z$ and $i(Z)$ via `transport`, and the same Haar measure on $M$ and $i(M)$ via `rangeRestrict`. All three quotient measures are compatible with their respective Haar measures. Assume the outer measure $\nu$ on $i(M)\backslash G$ is s-finite. Let $r$ be any complex scalar satisfying $D_G(j(s))^{1/2}=rD_M(s)^{1/2}$ for the semisimple part $s$ of $p$, using the absolute discriminants. This formulation requires no division.

For a compact test $f$ assume that the unnormalized ambient density at one is strongly measurable and integrable. Then there is an integrable function $v$ on $i(M)\backslash G$ whose integral against $\nu$ equals the normalized `perturbedJ` and whose value at every coset is

$$v(i(M)g)=r\,\omega(g)\,v_l(g)\,O_p^M(R_g f),\qquad
R_g f(y)=f(g^{-1}j(y)g).$$

Here `orbital` includes the Levi discriminant and the restriction of the character. As in `weightedOrbit`, a nontrivial character on the neutral centralizer gives zero. The conclusion includes integrability of the resulting outer density. It asserts no uniformity of the ratio or of the weights as $p$ varies.
