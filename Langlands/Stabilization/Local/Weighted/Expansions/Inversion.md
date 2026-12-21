# Inverting the correction coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.2, printed p. 281, (3)–(4). The statement isolates (4) for
the root product of II.1.5. The ambient root set `R` is that of the
**upper** group of the interval, denoted $\tilde R$ in (4). The subspace
`a` is $\mathfrak a_{\tilde M}$ and `centralSpace R` is
$\mathfrak a_{\tilde R}$. We sum over the split components $L$ of all
intermediate Levis. Equality of the two endpoint spaces detects the
one-element interval.

The family $r$ is `correctionFamily a ρ b`. At parameter $i\Lambda$ its
factor for a distinct positive restricted root $\alpha$ is
$\exp(i\Lambda(\rho(\alpha))\log b(\alpha)/2)$. The application takes
$b(\alpha)=|\alpha(t)-\alpha(t)^{-1}|_F$ in general position. The identity
is algebraic in the logarithms and allows arbitrary real inputs to Lean's
`Real.log`. Each vector is required to be parallel to its nonzero root.

The first factor $r_{\tilde M}^{\tilde L}$ uses `leviCorrection`, hence
just the roots vanishing on $L$. The second $r_{\tilde L}^{\tilde R}$ is
the number of the family induced by restricting the spectral parameter
to $L$, with chamber values from refinements. Both numbers use the regular
limit of Arthur's chamber sum with Euclidean covolumes. The assertion is

$$
\sum_{L}(-1)^{\dim a-\dim L}r_{\tilde M}^{\tilde L}r_{\tilde L}^{\tilde R}
=\mathbf 1_{a=\mathfrak a_{\tilde R}}.
$$

This is a finite root calculation. No identification with orbital integrals
or estimate on their errors is part of the statement.
