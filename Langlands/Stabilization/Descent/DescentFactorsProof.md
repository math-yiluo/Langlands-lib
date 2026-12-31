# Transfer factor ratios outside the distinguished places

`descentFactors` proves [DescentFactorsStatement](DescentFactors.md).
It computes the scalar between (7) and (8) of C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.8, pp. 897–898, using the local ratio calculation from VII.7.4,
p. 877 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## Transport and the local ratio

Fix a place outside $V$. Write $K_0=L(j(h_\star))$ and
$K_y=L(yj(h))$ for the two [levels on the cover](DescentCompact.md),
with $h=h_v[y]$. By [descentCompact](DescentCompactProof.md) there is a
stabilizer element $m$ and a lift $e$ of conjugation by $ij(m)$ such
that $e(K_0)=K_y$. The factor data specify their own lift $a_m$.
For every $t$ on the cover, $\pi(a_m t)=\pi(e t)$, and membership in
$K_y$ depends only on this projection. Thus
$$
 a_m t\in K_y \iff e t\in K_y \iff t\in K_0.
$$
Since $a_m$ is surjective, `level_eq` gives $a_m(K_0)=K_y$.

With the endoscopic argument fixed, the assumed transport and covariance
laws now give
$$
 \Delta_{K_0}(x)=\Delta_{K_y}(a_m x)
 =\omega_{\bar H}(i_{\rm ad}m_{\rm ad})^{-1}\Delta_{K_y}(x).
$$
The hypothesis $\Delta_{K_y}(x)\ne 0$ allows `comparison` to divide by
this value. This puts the old factor in the numerator, as required for
the change of normalization at $V$.

## Support and product

For each outside place $v$, the character identity for the same $m$ in
`descentCompact` identifies the ratio with the complex value of the unit
$$
 f(v)=\omega_v(h_{\star,v})\omega_v(h_v[y])^{-1}
       \omega_{\bar H,v}(i_{v,\rm ad})^{-1}\omega_v(g_v)^{-1}.
$$
`DescentOutside` assumes finite multiplicative support for each of the
four character families. The proof uses `fun_inv` and `fun_mul` to show
that $f$ has finite multiplicative support. As `Units.coeHom ℂ` preserves
one, the ratios have finite multiplicative support too.

By `map_finprod` the product of the ratios is the complex image of the
product of $f$. Distributing this product over multiplication and inversion
in $\mathbb C^\times$ gives
$$
 \mathrm{change}=\omega(h_\star)\omega(h[y])^{-1}
    \omega_{\bar H}(i_{\rm ad}^{V})^{-1}\omega(g^{V})^{-1},
$$
where the superscript $V$ denotes the part outside $V$. This is the
scalar in (8). Its application to the matching sum at $V$ is separate.
