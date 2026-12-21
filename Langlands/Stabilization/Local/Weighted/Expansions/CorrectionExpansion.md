# The signed correction expansion modulo a power saving

`CorrectionExpansionStatement` isolates the inference in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.2, printed
p. 281, (3)–(4), from II.1.7(12), p. 203. It uses equivalence in the
sense of II.3.1, p. 277, including the domains cut out by the characters
in $S$. The statement takes the estimates as hypotheses.

Use split-component coordinates, with $a$ the space of the initial Levi.
Larger Levis have smaller spaces. For $K\le L\le a$, let $R_K$ consist
of those roots of $R$ that vanish on $K$. Write $r(t)$ for the chamber
family with coefficient vectors $q_\alpha\alpha$, bases
$|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$ and spectral parameter divided
by two. Here $\chi_\alpha$ is an integral character on the split torus.
All nonzero restricted roots have their characters in $S$.
The coefficient $r_L^K(t)$ is the regular value for $L$ after inducing
this family from $a$ **inside $R_K$**. In particular the direct
coefficient $r_a^L(t)$ uses the chamber formula restricted to $R_L$,
as in `leviCorrection`.

For the functions $f_K(t)$ and constants $c_L$, assume the row estimates

$$
c_L \simeq \sum_{K\le L}r_L^K(t) f_K(t).
$$

The conclusion is

$$
f_a(t)\simeq\sum_{L\le a}(-1)^{\dim a-\dim L}r_a^L(t)c_L .
$$

Both sums range over Levi spaces. Each row may have its own positive
exponent. The relation `Equivalent` requires one such exponent for all
positive domain parameters, allowing the bound and neighborhood to
depend on that parameter.

In the orbital application $f_K$ evaluates the perturbed integral,
and $c_L$ evaluates the integral of the induced distribution. For the
inference these values enter only through the row estimates. This
formulation does not construct the orbital integrals or prove the
analytic estimates for them. It retains the sign of (3) explicitly.
