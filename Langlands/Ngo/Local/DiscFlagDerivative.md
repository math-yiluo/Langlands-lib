# Coefficient derivatives at an affine flag

`Langlands.Ngo.Local.DiscFlagDerivativeStatement` addresses the fixed flag
condition in the proof of Proposition 3.7.1 of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, pp. 46–47. The derivative assertion is
a derived step towards a bound on the dimension of families of such flags.

Let $G$ be split pinned over a field $k$, with characteristic map $\chi$
and finite Lie coordinates $C$. Take field extensions of $k$ with maps
$f:K\to L$ and $i:L[[t]]\hookrightarrow F$ of $k$-algebras, where $K$
is algebraically closed. Let $m:K[[t]]\to L[[t]]$ apply $f$ to coefficients
and let $r$ be evaluation at $t=0$ on $L[[t]]$.

Suppose $X\in\mathfrak g(K[[t]])$ has characteristic map value $a$ and
$Y\in\mathfrak g(L[[t]])$ reduces into the positive Borel Lie algebra.
Let a frame $j\in G(F)$ satisfy
$$
\operatorname{Ad}(j)i(Y)=i(m(X)).
$$
Then $\chi(Y)=m(a)$ on the whole disc. Equip $L,L[[t]],F$ with
$k$-algebra sections of the dual-number projections. Write $d$ for such a
section and $\partial$ for its coefficient of $\epsilon$. Suppose
$\partial$ on $L$ vanishes on $f(K)$, the section on $L[[t]]$ acts
coefficientwise, and the sections on $L[[t]]$ and $F$ agree along $i$.
If $d_F(j)=j(1+\epsilon v)$, then there exists a Lie vector $w$ over
$L[[t]]$ satisfying
$$
C(w)=\partial C(Y),\qquad [i(Y),v]=i(w),\qquad
r(w)\in\mathfrak u(L),
$$
where $U$ is the unipotent radical of the positive Borel. The assertion
concerns a given frame and compatible sections. It does not assert that
such variations span the tangent space of a flag family.
