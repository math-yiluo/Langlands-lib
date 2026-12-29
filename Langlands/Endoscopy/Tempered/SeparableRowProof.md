# Separability and the self-dual quotient normalization

`Langlands.Endoscopy.Tempered.separableRow` proves `SeparableRowStatement`.
This normalization is a step toward the comparison of regular orbital
terms in [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3),
pp. 188–189. It applies term by term and requires no common invariant fiber.

## Nonvanishing of the quotient determinant

First work in the ambient algebra and suppose $[x,y]$ commutes with $x$.
Polynomial induction gives
$$
[p(x),y]=p'(x)[x,y].
$$
The constant case uses centrality of scalars. For multiplication by the
variable, move $x$ past $[x,y]$ and use the product rule. If $p(x)=0$ and
$p$ is separable, evaluating a Bézout identity for $p,p'$ gives a left
inverse for $p'(x)$. In fact, $u p + v p'=1$ gives $v(x)p'(x)=1$.
Multiplying $p'(x)[x,y]=0$ on the left by $v(x)$ gives $[x,y]=0$.

For a row representative $X_j$ let $d_j=d(X_j)$ and $x=\iota(X_j)$.
If the induced map on $Y/\ker d_j$ kills the class of $z$, then
$d_j^2z=0$. Thus $[x,[x,\iota(z)]]=0$, so the calculation gives
$\iota(d_j z)=[x,\iota(z)]=0$. Injectivity of $\iota$ implies that
the class of $z$ is zero. The quotient endomorphism is injective and
the quotient is finite dimensional, proving `detModuloKernel` is nonzero.

## Rescaling the quotient measures

With the given exponential chart, conjugation action and symmetric
nondegenerate pairing for which each $d_j$ is skew, `selfDualFrame`
now gives a positive coefficient $a_j$ relative to the self-dual measure
for the restricted pairing on $\ker d_j$. Apply `normalizeFrame` to the
kernel inclusion. The resulting term $U_j$ has mass coefficient one,
quotient measure $a_j\nu_j$, and weight $w_j/a_j$. Its orbital integral
is $a_j$ times the original integral. The weighted distribution is
unchanged term by term and hence also after summation.

`SeparableRow.scale` identifies the two representatives and the measurable
spaces in the quotient measure identity. For the original term $T_j$ it gives
$$
U_j.\mathrm{slice}(s,n,V)=a_j\,T_j.\mathrm{slice}(s,n,V).
$$
In a `RegularSlices` witness, `SeparableRow.transfer` keeps the compact open set, its
isolated orbit, and the measured germ value. Divide the slice coefficient
by $a_j$ on passing to the normalized row and multiply by $a_j$ on
returning. Both the coefficient identity and the volume identity follow.
The excluded orbits stay excluded because all representatives are unchanged.
