# Entire sections and the holomorphic Whittaker integral: proof

`Langlands.Endoscopy.SU21.entireSection` proves
[`EntireSectionStatement F E`](EntireSection.md) for a quadratic extension
$E/F$ of characteristic-zero nonarchimedean local fields with the module
topology, in independent universes `u` and `v`. The statement formulates the
holomorphic continuation of the Whittaker integral used by Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, p. 60 (registered as
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The
argument below is the one implemented in the Lean file. All auxiliary declarations are private to the
namespace `Langlands.Endoscopy.SU21.EntireSectionProof`.

## Notation

As in [Coordinates](Coordinates.md) and [Induced](Induced.md), `group F E` is
the special unitary group of $J=\begin{psmallmatrix}0&0&1\\0&-1&0\\1&0&0\end{psmallmatrix}$,
the Weyl representative is $w=J$, the torus is
$m(a)=\mathrm{diag}(a,\bar a/a,\bar a^{-1})$ and $n(b,c)$, $b\in E$, $c\in E_0$
(the trace-zero line), is the unipotent radical with corner entry
$p(b,c)=\tfrac12 b\bar b+c$ (`pivot b c`). A function $f\in I(s,\chi,\mu)$ is
locally constant and satisfies
$f(m(a)n(b,c)g)=\chi(a)\mu((a/\bar a)^{-1})|a|^{s+1}f(g)$, with $|\cdot|$ the
residue-normalized absolute value of $E$. The open-cell restriction is
`cell f 1 b c` $=f(w\,n(b,c))$. Write $(r_1,r_2,r_3)$ for the last row of $g$.

Several algebraic facts are proved again in this file because the versions in
`TestSectionProof` and `WhittakerProof` are private there: the row identity
$r_1\bar r_3+r_3\bar r_1=r_2\bar r_2$, the fact that the last row of
$m(a)n(b,c)g$ is $\bar a^{-1}(r_1,r_2,r_3)$, that the last row of $w\,n(b,c)$
is $(1,b,p(b,c))$, and that the last row of $g$ is never zero.

## Lifting a vector along a weight function

The central construction is `lift`. Given $v\in I(z,\chi,\mu)$ and a function
$\rho$ on the group, put
$$
 f_s(g)=\exp\bigl((z-s)\log\rho(g)\bigr)\,v(g).
$$
`lift_isEntireSection` shows that $(f_s)$ is an entire family with $f_z=v$
whenever $\rho(m(a)n(b,c)g)=|a|^{-1}\rho(g)$, and $\rho$ is positive and
locally constant at every $g$ with $v(g)\ne0$. Indeed the factor
$|a|^{-(z-s)}$ turns $|a|^{z+1}$ into $|a|^{s+1}$, so $f_s\in I(s,\chi,\mu)$.
Each $s\mapsto f_s(g)$ is an exponential of an affine function times a
constant. Near a point where $v$ vanishes, $v$ vanishes identically. Near a
point where $v$ does not vanish, both $v$ and $\rho$ are constant. In either
case $g\mapsto(s\mapsto f_s(g))$ is locally constant.

**Arbitrary vectors.** For the first assertion `exists_lift` takes
$\rho(g)=\max(|r_1|,|r_2|,|r_3|)$ (`rowMax`). The transformation law follows
from the last-row formula and `abs_conjugation` ($|\bar a|=|a|$, proved in
`JacquetProof`). Positivity holds because the last row is nonzero. Local
constancy holds because near $x_0\ne0$ the absolute value is constant, and near
any $x_0$ with $|x_0|\le M$, $M>0$, it stays $\le M$ (`abs_eventually_eq`,
`abs_eventually_le`). Hence the maximum keeps its value $M$ near $g_0$.

**Fixed tensor data.** For the second assertion, `sec` is the section
$$
 g\longmapsto \lambda(r_1)\,\varphi(r_2/r_1)\,h\bigl(\mathrm{skew}(r_3/r_1)\bigr)
$$
of `TestSectionProof`, with $\lambda(r_1)$ the inducing weight read off from
$r_1$ and $\lambda(0)=0$. Its open-cell restriction is $\varphi(b)h(c)$
(`sec_cell`), and it lies in $I(s,\chi,\mu)$ (`sec_mem`, whose local constancy
at the boundary uses the compact support of $\varphi\otimes h$). This file
repeats the construction because it is private in `TestSectionProof`.
`exists_test` lifts $v=$ `sec 0` with $\rho(g)=|r_1|$. This satisfies the
transformation law, is positive where $v\ne0$ (since $\lambda(0)=0$), and is
locally constant there. On the open cell $r_1=1$, so $\rho=1$ and
$f_s(w\,n(b,c))=\varphi(b)h(c)$ for every $s$. Each $f_s$ is therefore a test
section for $\varphi\otimes h$.

## Uniform compact support

Let $(f_s)$ be an entire family and $u\in E$. The function
$K(g)=(s\mapsto f_s(g\,n(u,0))-f_s(g))$ is locally constant, and $K(1)=0$
because each $f_s$ is left invariant under $n(u,0)$ (`left_n`).
`exists_small` turns local constancy at the identity into a value
$0<\gamma\le1$ of the valuation such that $K(w\,n(\xi,\eta)\,w)=K(1)=0$
whenever $v(\xi),v(\eta)<\gamma$. Here $v$ is the valuation of $E$, and
$w\,n(\xi,\eta)\,w\to1$ as $(\xi,\eta)\to0$ by `continuous_n` and `n_zero`.
Since $\gamma$ is chosen from $K$ and does not depend on $s$, this is the step
where uniform local constancy is used.

`cell_bound` adapts the support estimate of `WhittakerProof`. Let
$k\in I(s,\chi,\mu)$ vanish at $w\,n(\xi,\eta)\,w$ whenever
$v(\xi),v(\eta)<\gamma$, and let $k(w\,n(x,y))\ne0$. Then
$$
 \gamma^2 v(2)^2 v(x)\le1,\qquad \gamma^2 v(2)^2 v(y)\le1 .
$$
For $a=p(x,y)\ne0$, `cell_factor` (from `JacquetProof`) writes
$w\,n(x,y)=m(a)\,n(\cdot)\,w\,n(\xi,\eta)\,w$ with $\xi=-x/a$ and
$\eta=-y/(a\bar a)$. So $k(w\,n(x,y))\ne0$ forces $v(\xi)\ge\gamma$ or
$v(\eta)\ge\gamma$. Together with $v(x)^2\le v(a)$ and $v(2)v(y)\le v(a)$
(`sq_le_pivot`, `two_mul_le_pivot`), either case gives
$\gamma^2v(2)v(a)\le1$. The bounds on $v(x)$ and $v(y)$ then follow by the same
two inequalities.

`uniform_support` applies this to $k=R_{n(u,0)}f_s-f_s\in I(s,\chi,\mu)$ with
$d=\gamma^2v(2)^2$. For every $s$, the open-cell restriction of $k$ vanishes
outside the product of the closed ball of radius $d^{-1}$ in $E$ with the
closed ball of radius $d^{-1}$ in $E_0$. This product is compact because $E_0$
is closed in $E$ and closed balls of a local field are compact.

## Holomorphy of the regularized integral

Put $G(p)=(s\mapsto \mathrm{cell}(R_{n(u,0)}f_s-f_s)(p))$ for
$p=(b,c)\in E\times E_0$. Then $G$ is locally constant, vanishes outside the
compact set $C$ above, and each $G(p)$ is entire.
`differentiable_integral` shows that
$$
 s\longmapsto\int_E\int_{E_0}G(b,c)(s)\,\psi_E(-b)\,dy\,dx
$$
is entire. A locally constant function is constant on the pieces of a finite
cover of the compact set $C$, so $G$ takes finitely many values. Let $T$ be
the set of its nonzero values. For each $g\in T$ the indicator $e_g$ of
$\{G=g\}$ is continuous and vanishes off $C$, and
$G(p)(s)=\sum_{g\in T}g(s)\,e_g(p)$. Continuous compactly supported functions
are integrable on $E\times E_0$, which gives the inner and outer integrability
(`integrable_of_compact`). The integral is then
$\sum_{g\in T}g(s)\int\!\!\int e_g\,\psi_E(-b)$, a finite combination of entire
functions. Dividing by the constant $\psi_E(u)-1$ gives holomorphy of
`regularWhittaker`.

## Comparison on $\Re s>0$

Let $\Re s>0$. `jacquet` (the proof of [`JacquetStatement`](Jacquet.md))
gives integrability of $c\mapsto f_s(w\,n(b,c))$ for every $b$, since
$\Re s>-\tfrac12$. It also gives integrability of $(b,c)\mapsto f_s(w\,n(b,c))$
on $E\times E_0$. The inner integral is therefore integrable in $b$, and
multiplying by the unitary character $\psi_E(-b)$ keeps it integrable. So
$f_s$ satisfies `WhittakerIntegrable`. `whittakerStatement` (the proof of
[`WhittakerStatement`](Whittaker.md)) provides a functional $\Omega$ on
$I(s,\chi,\mu)$. It agrees with the iterated integral on Whittaker-integrable
vectors and with `regularWhittaker` for every $u$ with $\psi_E(u)\ne1$.
Combining the two identities gives
$\mathrm{regularWhittaker}(\psi_E,dx,dy,u,f_s)=\mathrm{whittaker}(\psi_E,dx,dy,f_s)$.
