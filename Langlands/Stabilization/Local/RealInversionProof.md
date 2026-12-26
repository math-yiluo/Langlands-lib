# Extension for the inversion action

`RealInversion.globalize` proves `RealInversion.Statement`, the real-place
case for a factor with inversion action in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9, p. 1253.
Write $P(x)=x\sigma(x)$, $j$ for the inclusion at the complex place and
$q:C_E\to C_E/P(C_E)$ for the quotient map.

The proof uses the circle as representatives modulo local norms. For
$z\in\mathbb C^\times$ write $z=u(a\bar a)$ with $u=z/|z|$ and
$a=\sqrt{|z|}$. The image of $a\bar a$ is $P(j(a))$ by
`conjugate_atComplex` in `RealInversionPlace`. If $j(u)$ belongs to the
image of $P$, it is fixed by $\sigma$. Injectivity of $j$ gives
$\bar u=u$, so $u^2=1$. The negative sign is excluded by
`not_norm_neg_one` in `RealInversionSign`. This proves both injectivity
of $qj$ on the circle and the full local norm criterion.

By `RealInversionCompact` the quotient is compact and Hausdorff. Apply
`CompactExtension.extend` to the circle mapping into this quotient by
$qj$ and to the restriction of $\chi$ to the circle. Pull the resulting
character back by $q$. It agrees with $\chi$ on the circle, and both
characters on the local factor kill $a\bar a$, giving agreement on all of
$\mathbb C^\times$. Triviality on $P(C_E)$ is exactly equivariance for
inversion.
