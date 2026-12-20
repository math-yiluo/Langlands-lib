# The normalized transition on a nonsplit extension

`Langlands.Endoscopy.CoTempered.mixedTransition` proves
[`MixedTransitionStatement`](MixedTransition.md). The comparison comes from the
proof of Proposition 4.5.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, pp. 94–96, especially the ratio of actions on p. 95 and
the normalized operator on p. 96. The argument here takes the nonsplit sequence
and the operator identities in `MixedTransition.Comparison` as hypotheses.

## Extending the quotient

Write $R(z)$ for `middle` and $L(z)$ for `diagonal`. For each $x\in U$ and
algebraic linear form $\ell$ on $V$, apply $\ell$ to `natural` and cancel
$a(z)$ on a punctured neighborhood of zero. This gives
$$
  \ell(R(z)jx)=\frac{b(z)}{a(z)}\,\ell(jL(z)x).
$$
The neighborhood may depend on $x$. Both coefficients are analytic at zero by
`reg` and `regSub`, the latter applied to $\ell\circ j$.

If $U$ were zero, the zero intertwiner would retract $j$. Thus we can choose
$x\ne 0$. As $L(0)=S$ is invertible and $j$ is injective, $jL(0)x\ne 0$.
Choose $\ell$ nonzero on this vector by `Module.Projective.exists_dual_ne_zero`.
The denominator in
$$
  f(z)=\frac{\ell(R(z)jx)}{\ell(jL(z)x)}
$$
stays nonzero near zero by continuity. Hence $f$ is analytic at zero and agrees
with $b/a$ on a punctured neighborhood. Set $c=f(0)$.

Now take arbitrary $x$ and $\ell$ again. The functions $\ell(R(z)jx)$ and
$f(z)\ell(jL(z)x)$ extend the same punctured germ. By
`LocalFactor.ExtendsAtZero.unique` their values agree at zero. Algebraic
linear forms separate points (`Module.forall_dual_apply_eq_zero_iff`), so
$R(0)j=cjS$.

## Determining the value

Let $D$ denote `signed`. Suppose $d=\beta c-r\ne 0$ and put
$$
  B=d^{-1}(\beta R(0)-D).
$$
The two quotient identities give $qB=0$. The two restrictions to the
submodule give $Bj=jS$. Both terms in the difference intertwine the same
twist, so $B I(g)=I(\theta g)B$.

By exactness $B$ takes values in $\operatorname{im} j$. Invert $j$ onto
its image using `LinearEquiv.ofInjective` and then apply $S^{-1}$. The
resulting linear map $p:V\to U$ satisfies $jSp=B$. It is equivariant since
$$
  jSpI(g)=BI(g)=I(\theta g)B=I(\theta g)jSp=jS\delta(g)p
$$
and $jS$ is injective. Also $jSpj=Bj=jS$, so $pj=1$. This contradicts
nonsplitting. Consequently $\beta c=r$ and $c=r/\beta$ since $\beta\ne 0$.
Substitution gives both the claimed extension value and the restriction of
$R(0)$ to the diagonal submodule.
