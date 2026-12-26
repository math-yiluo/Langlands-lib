# Substitution for products of shifted real logarithms

This is an auxiliary analytic argument for the independence step in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.3, printed pp. 500–502 (PDF pp. 527–529). The source
separates products by approaching a wall. Here the argument takes
place on a line with a finite set $S$ of singularities.

`SquarefreeExpression S F` says that a complex-valued function of real
coordinates depends only on the coordinates indexed by $S$ and is
affine separately in each. `shiftedProduct` checks this for products of
factors $a_i+x_{p_i}$ with distinct $p_i\in S$, by isolating the factor
with any prescribed index when it occurs. The property survives linear
combinations and fixing one coordinate.

`vanish` proves that if $F((\log(t-p))_p)$ vanishes near some point to
the right of every $p\in S$, then $F(x)=0$ for all $x$. The version
`vanish_atTop` starts from vanishing for all sufficiently large $t$.

For the local step, `not_log_quotient` rules out a meromorphic function
$q$ near $p$ equal to $\log(t-p)$ immediately to its right. Divergence
of the norm forces strictly negative order. Consequently $(t-p)q(t)$
has order at most zero and cannot tend to zero from the right, in
contradiction with continuity of $x\log x$ at zero. In `split_log`,
if $f(t)\log(t-p)=g(t)$ on that side with $f,g$ real analytic near $p$,
the isolated zeros theorem would give such a quotient $g/f$ unless
$f$ vanishes identically near $p$. Then $g$ vanishes there as well.

Induct on $S$, removing its maximum $p$. Interpolation in that coordinate
expresses the function as $f(t)\log(t-p)+h(t)$. The functions $f,h$ are
analytic near $p$ because the remaining singularities are smaller.
The analytic identity theorem on $(p,\infty)$ lets us apply `split_log`
with $g=-h$. Thus the expressions obtained by fixing $x_p$ to either
zero or one vanish on the remaining logarithmic curve near $p$. Apply
induction to both and interpolate. For the empty set the expression
is constant.

On an affine line $H_0+tW$, a nonconstant form $\alpha$ gives
$\log|2\alpha(H_0+tW)|=\log|2\alpha(W)|+\log(t-p_\alpha)$ to the right
of its zero $p_\alpha$. The result above permits arbitrary substitutions
for the latter logarithms when the zeros within each product are
distinct. The passage from root systems to such a line is in
`SeparatingLine`, the passage from a germ estimate to an exact identity
in `RayLimit` and `RayPolynomial`, and their combination in
`SeparationProof`.
