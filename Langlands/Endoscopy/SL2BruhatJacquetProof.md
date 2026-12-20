# The two Bruhat terms of the Jacquet module of an SL₂ principal series

`Langlands.Endoscopy.SL2.bruhatJacquet` proves
[`BruhatJacquetStatement F`](SL2BruhatJacquet.md) for every nonarchimedean
local field $F$. Let $I$ be the normalized principal series `principalSeries χ s`
for a quasicharacter $\chi$ and $s\in\mathbb C$. Write $J=I_N$ for its
unnormalized coinvariants under the upper unipotent subgroup, with projection
$f\mapsto [f]$. We use the [pinned chart](SL2Model.md)
$u(b)=w^{-1}n(b)$ and write $t_a=\operatorname{diag}(a,a^{-1})$.

## Evaluation and its kernel

Every element of $N$ has the form $n(t)$, since the first entry of its
diagonal and its inverse are both one. Left invariance of sections under
$n(t)$ gives $f(1\cdot n(t))=f(1)$. Thus `Jacquet.lift` defines a functional
$\mathrm{ev}([f])=f(1)$ on $J$. By the normalized covariance law,

$$
\mathrm{ev}(t_a[f])=f(t_a)=\chi(a)|a|^{s+1}\mathrm{ev}([f]).
$$

For $\varphi\in C_c^\infty(F)$ let $E\varphi$ be the section `test χ s φ`.
The [test model](SL2TestModel.md) gives its existence and
$(E\varphi)(u(b))=\varphi(b)$. Uniqueness on the chart gives linearity
of `extendTest`. The defining formula gives $(E\varphi)(1)=0$.
Since $u(b)n(t)=u(b+t)$, the map $\varphi\mapsto[E\varphi]$ factors through
translation coinvariants. In `openCell` the left regular action on
`Multiplicative F` sends $\varphi(b)$ to $\varphi(-y+b)$, corresponding to
right translation by $n(-y)$.

The first clause of [`family`](SL2FamilyProof.md) writes every section
vanishing at $1$ as $E\varphi$. Lifting a class to a section now proves
exactness at $J$ in

$$
C_c^\infty(F)_{(F,+)}\longrightarrow J
  \xrightarrow{\mathrm{ev}}\mathbb C\longrightarrow 0.
$$

Choose $\varphi_0$ to be the characteristic function of a compact open
neighborhood of zero. The right translate of $E\varphi_0$ by $u(0)$ has
value one at $1$, proving surjectivity. By
[`Jacquet.haarCoinvariantsDimension`](../Representation/Jacquet/HaarCoinvariantsDimensionProof.md)
the space on the left has dimension one, so the kernel has dimension at most one.

## Survival of the open-cell class

Equip $F$ with its Borel measurable space and choose additive Haar measure
$db$. For $f(1)=0$, the chart restriction is a test, so we can integrate it
and write $L(f)=\int_F f(u(b))\,db$. We prove directly that $L$ vanishes on
all relations in $I$. In a generating relation $n(t)f-f$ the original
section $f$ may have nonzero value at $1$. Nevertheless, for
$g(b)=f(u(b))$ the chart difference $g(b+t)-g(b)$ is compactly supported by
`exists_difference_chart`. The function $g$ is continuous. Hence
[`integral_sub_translate_eq_zero`](SL2JacquetProof.md) applies to the
opposite difference. Its proof cuts $g$ off on a compact ball containing
both $t$ and the support of the difference, so translation by $t$ preserves
the ball. Negating gives zero for the generating relation. Every relation
vanishes at $1$ by evaluation, so the integrals in the addition step of
`Submodule.span_induction` are integrable. This proves `integral_relation`.

The integral of $\varphi_0$ is finite and positive because its defining set
is compact, open and nonempty. Thus $v=[E\varphi_0]$ is nonzero and spans
$\ker\mathrm{ev}$. The lemma `dimensions` uses `Module.Finite.of_exact` for
finite dimensionality, then rank-nullity gives $\dim_{\mathbb C}J=1+1=2$.

## Action on the kernel

The evaluation law implies $t_av=cv$ for some scalar $c$. Putting
$f=E\varphi_0$, we have $L(cf-t_af)=0$ by `integral_relation`. Both
sections vanish at $1$. The open-chart change of variables in
[`intertwine_covariant`](SL2ContinuationProof.md), evaluated at the identity,
gives

$$
cL(f)=L(t_af)=\chi(a^{-1})|a|^{-s-1}|a|^2 L(f).
$$

Here $|a|^2$ comes from $b\mapsto a^{-2}b$. Cancelling the nonzero integral
gives $c=\chi(a^{-1})|a|^{1-s}$. Linearity gives this action on the whole
kernel. The argument applies even when the two characters coincide and
requires no splitting of the filtration.
