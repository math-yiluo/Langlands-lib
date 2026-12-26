# A common direction for the weight and the coroot inequalities

`chamberInversion` proves `ChamberInversionStatement`, the chamber and
Fourier part of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.3, printed pp. 938–941 (PDF pp. 378–381): the sum
(1) on p. 939 and the finiteness argument in the proof of Proposition (i).
It uses the translated support of the weights from VIII.1.1 (1), p. 935,
and the affine exponent, coroot normalization and probability measure of
VIII.1.2, pp. 936–938. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Route compared with the source

On p. 940 the point $\nu_{\tilde S}$ tends to infinity so that
$|\nu_{\tilde S}|$ stays comparable with every
$\langle\nu_{\tilde S},\check\alpha\rangle$, $\alpha\in\Sigma^{\tilde S}$,
and the source uses that $\langle\alpha,X\rangle$ is bounded below when
$\omega_{\tilde S}(X)\neq0$. The Lean proof makes one choice that serves
both purposes: a linear form $w$ positive on the coroot rays of the chamber
and nonnegative on the open chamber. Its large multiples are admissible
shifts, and $w$ is bounded below on the support of $\omega_P$. The
analytic input is `shiftedCoefficient`, whose proof is described with the
module `Langlands.Stabilization.Local.ShiftedCoefficientProof`.

## Finding a direction

The chamber $P$ is the set of roots positive at some regular point $p$ of
$a$. Let
$$
 K=\{y\in a:\langle r,y\rangle\ge\langle r,p\rangle
                  \text{ for all }r\in P\}.
$$
This set contains $p$ and is closed and convex, being cut out by finitely
many linear inequalities. By `exists_norm_eq_iInf_of_complete_convex` it
has a point $v$ nearest to zero. The form $w(x)=\langle v,x\rangle$ is
strictly positive on each projected root of $P$: projection to $a$
preserves the pairing with $v$, and
$\langle r,v\rangle\ge\langle r,p\rangle>0$. If $x$ lies in the open
positive chamber, then $v+x\in K$. The variational inequality for the
nearest point gives $\langle -v,x\rangle\le0$, which is the second
condition on $w$. This is `exists_direction`.

## Shifts and support

By regularity of $p$ and closure of $R$ under negation, each root with
nonzero projection lies in $P$ or has its negative there. Therefore
$w(d)\ne0$ for every exponent $d$ in the list of factors, since $d$ is a
positive multiple of a nonzero projected root. If the constant $c$ is
nonzero, take $t>\log |c|/w(d)$. The sign of $w(d)$ determines the
direction of the strict inequality between $\exp(tw(d))$ and $|c|$, as
`DeepShift` requires. Induction over the list gives the simultaneous
eventual assertion. Factors with $c=0$ impose no condition.

For fixed $P$, let $z$ be the translation from the support property of
$\omega_P$. Every height $x$ with $\omega_P(x)\ne0$ has $x-z$ in the open
positive chamber, so $w(x)\ge w(z)$. Apply `shiftedCoefficient` with the
direction $w_P$, the two shifts $\nu_P,\nu'_P$ and the bound $w_P(z)$ to
the affine integral. The nonzero terms for $P$ have finite support and
their integrals do not depend on the admissible shift. A finite union over
chambers proves the support assertion. Equality of the summands gives
equality of the two `finsum`s.
