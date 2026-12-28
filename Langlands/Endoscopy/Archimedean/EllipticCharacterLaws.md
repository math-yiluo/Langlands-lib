# Character rows and the four elliptic Paley–Wiener conditions

Mœglin–Waldspurger IV.1.2–4, pp. 429–433, describe the phase action,
imaginary twists and the conditions on the elliptic values of a trace
transform. `EllipticCharacterLawsStatement` is a reduction of these
conditions for one group and one test $f$. It assumes continuous adjoint
maps, a height giving split coordinates and an extension $F$ of the
section rows $D$ in the sense of `EllipticSection.ExtendsRows`.

For each elliptic lift $p$, the function $z\mapsto F_p(z)(f)$ is entire.
If $q$ is conjugate to the lift obtained from $p$ by a phase $b$ and an
imaginary twist $u$, then
$$
F_q(z)(f)=bF_p(u+z)(f).
$$
For a normalized lift $p$, `EllipticSection.traceValues` at $(p,a,t)$
is $aF_p(t)(f)$. The lift obtained by applying $a$ and $t$ is elliptic,
and this value equals its character at parameter zero evaluated on $f$.

For any nonnegative size function $d$, the four conditions of
`EllipticSection.Conditions` on these values are equivalent to the
existence of $r>0$ such that for every natural number $N$ some $C_N\ge0$
satisfies
$$
(1+d(p_i)+\|z\|)^N e^{-r\|\operatorname{Re}z\|}\,|D_i(z)(f)|\le C_N
$$
for all representatives $p_i$ of the section and all complex parameters
$z$. The size in IV.1.4 is the norm of the infinitesimal character. This
reduction leaves the uniform estimate for that choice to be established.
