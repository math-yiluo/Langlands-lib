# Parabolic integration on the regular transfer quotients

The comparison of induction and transfer in Arthur, *A stable trace formula I*, §10, pp. 139–140, uses normalized orbital integrals as in §1, pp. 17–19. Here we derive the source calculation for the ordinary components of `LocalTestData`. The measure argument follows `SimultaneousTransfer.ParabolicChart.quotientMeasure` and `parabolicOrbit`. We use convergence of the given orbital integrals and continuity on the ambient component, so the calculation also accommodates support compact modulo the center.

`Parabolic` records the coordinate inclusion $i$, a closed radical subgroup $U$ normalized by the image, Haar measures on $U$ and the given compact subgroup $K$, and a positive half modulus $\rho$ specified by its action on radical measure. `Common` fixes regular points $p,r=i(p)$, Iwasawa integration in the order $i(m)uk$, and an identification of their full centralizers by $i$ preserving the chosen centralizer Haar measures. These are hypotheses on coordinates and measures. The structure does not certify a geometric parabolic.

`Common.preserving_cosets` descends Iwasawa integration to the two quotients by `quotientMeasure_eq_smul_map_product`. At $y=m^{-1}pm$ the image of the ambient orbit map is
$$
k^{-1}i(y)\bigl(i(y)^{-1}u^{-1}i(y)u\bigr)k .
$$
`Jacobian` assumes that the parenthesized substitution takes radical measure to $d^{-1}$ times itself, with $d>0$, and that $\rho(y)=\rho(p)$. `shift_measure` extends this change of variables over the compact coordinate.

Suppose the Levi test $g$ is given by the normalized constant term
$$
g(y)=\rho(y)\int_{U\times K}f(k^{-1}i(y)uk)\,du\,dk
$$
on the indicated component. `Common.classical` pulls back the convergent ambient quotient integral, applies Fubini and makes the radical substitution on each fibre. The classical Levi integral is $\rho(p)d$ times the ambient integral. `Common.normalized` inserts the two discriminant weights, giving the factor $k_0$ when $w_M(p)\rho(p)d=k_0 w_G(r)$. This last scalar identity and the Jacobian are separate inputs.
