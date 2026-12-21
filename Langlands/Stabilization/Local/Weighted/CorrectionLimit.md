# Correction coefficients at zero

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 186–187, and II.1.5, pp. 194–196, use two limits.
The spectral parameter tends to zero in forming the coefficients. The
point of the split torus tends to one in the orbital integral.

## Spectral parameter

Let $R$ be the ambient root set, $a=\mathcal A_{\tilde M}$ and
$L=\mathcal A_{\tilde L}\subseteq a$. For the Arthur or modified root
product $c$, `leviCorrection R a L c` is the coefficient $r_{\tilde M}^{\tilde L}$.
On the roots $R_L$ vanishing on $L$, it uses the same chamber formula,
with only the factors for the distinct positive restricted roots in
$R_L$. In terms of `familyZeroValue` this gives

$$
\lim_{\Lambda\to 0}\sum_{P\in\mathcal P^{\tilde L}(\tilde M)}
c_P(i\Lambda)\theta_P^{\tilde L}(i\Lambda)^{-1}.
$$

The domain of the limit excludes zeros of the denominators. The
Euclidean normalization of $\theta$ is that of `GMFamily.theta`. This
operation expects the formula on all positive sets, as supplied by
`correctionFamily` and `arthurCorrectionFamily`.

For the comparison family $c=r/r^{\mathrm{Art}}$, `comparisonPrime`
is $c'_Q(0)$ in II.1.5(2), p. 195. It takes the limit of
`GMFamily.dPrime` along `primeRegular`, excluding zeros of its two
types of denominators. Both definitions use `limUnder` and hence need
convergence on a nontrivial filter for their interpretation as limits.

## Torus parameter

Write $\chi(\alpha)$ for the integer coordinates of the root character
on the split torus. `perturbationBase` evaluates
$|\alpha(t)-\alpha(t)^{-1}|_F$ using `LogGerm.eval` and the
residue-normalized absolute value. `offRootWalls` excludes its zeros for
every nonzero restricted root. This condition concerns the factors only.

For $\delta=n\alpha$ with $\alpha$ indivisible and $n>0$,
`multiplicityBase` is $|n|_F$. This is well defined when the indivisible
roots partition the nonzero roots by positive integer multiples. It is
the factor left after cancelling $|\alpha(t)-\alpha(t)^{-1}|_F$ near
one in the argument of II.1.5, pp. 195–196. On vectors admitting no such
expression the definition returns one.
