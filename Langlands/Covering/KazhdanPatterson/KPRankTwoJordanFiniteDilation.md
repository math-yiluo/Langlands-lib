# Finite dilations and the limiting Jordan functional

Assume that for all idèles $u$ the two adèlic tests satisfy
$g(u)=\sum_{i\in S}z_i f(t_i u)$ for a finite family of idèles $t_i$.
For continuous compactly supported $f$ and continuous character $\chi$,
each dilated test is continuous and supported in an inverse translate of
the support of $f$. Finite-height integrability from
`KPRankTwoJordanMellinConvergence` permits termwise integration.

If the twisted Mellin cutoff of $f$ converges to $a$, then that of $g$
converges to

$$
\left(\sum_{i\in S}\frac{z_i}{|t_i|\chi(t_i)}\right)a.
$$

Indeed, `jordanTwistedMellin_dilate` rewrites each term as a fixed shift of
the original cutoff divided by the Mellin factor, and each shift preserves
the limit. `jordanMellinValue_finite_dilation` applies this to a test $f$
satisfying `JordanTranslationBound` for a unitary character trivial on the
split section and principal idèles and nontrivial on norm-one idèles.
