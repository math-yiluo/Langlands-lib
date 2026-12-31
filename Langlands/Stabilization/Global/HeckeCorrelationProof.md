# Closure under translated correlations

`heckeCorrelation` proves [HeckeCorrelationStatement](HeckeCorrelation.md)
for an affine connected reductive group over a number field, with
$X=\{1\}$ and $\theta=\mathrm{id}$. For a test $f$, an adelic element
$g$ and any Haar measure $da$, put
$$h(x)=\int f(a)\,\overline{f(x^{-1}ag)}\,da.$$
We verify the conditions of [HeckeData.space](Hecke.md).

## Support, central character and continuity

Since $X=\{1\}$, compact support modulo $X$ gives compact support of
$f$, and the central character law for $h$ reduces to $\chi(1)=1$.
If $h(x)\ne0$ there is an $a$ with $a$ and $x^{-1}ag$ both in the
support of $f$. Hence the support of $h$ lies in the compact image of two
copies of the closed support of $f$ under $(a,b)\mapsto agb^{-1}$.
Restricting the integration to the closed support of $f$ gives continuity
by continuity of the integrand in both variables.

## Plot smoothness at infinity

For smoothness, fix a finite adelic coordinate $b$ of $x$. Write $p(a)$
for the inverse of the infinite coordinate of $ag$ and $q(a)$ for $b^{-1}$
times its finite coordinate. With $z$ the infinite coordinate of $x$, the
second factor of the integrand is $u_a(p(a)z)$ where
$u_a(t)=\overline{f(t^{-1},q(a))}$. The manifold description of plot
smoothness for a connected reductive group gives smoothness in $t$.
The map $a\mapsto u_a$ is locally constant as a map into functions.
Indeed, for $a'$ near $a$, the element $q(a)^{-1}q(a')$ lies in the
open finite right stabilizer of $f$, so $u_{a'}(t)=u_a(t)$ for every $t$.

The private type `Family` packages a locally constant family of smooth
functions. The lemma `smooth_integral` treats all such families simultaneously.
Left-invariant derivatives commute with pullback by left translation
and with multiplication by $f(a)$. They preserve local constancy of the
family before translation. For every such family $U$, the function
$(a,z)\mapsto U_a(p(a)z)$ is jointly continuous by local constancy.
On the product of the closed support of $f$ and a compact neighborhood
of $z$ it is bounded. Thus a constant multiple of $|f(a)|$ dominates
the corresponding weighted integrand. This bound is integrable because
$f$ is continuous with compact support. Applying
`contMDiff_integral_of_dominated_invariantDerivatives` and then
`reductive_isPlotSmooth_iff_contMDiff` gives plot smoothness of the slice.

## One bound for both translations

Left invariance of $da$ in the first line and the group law in the second give
$$
\begin{aligned}
h(k^{-1}x)&=\int f(k^{-1}a)\,\overline{f(x^{-1}ag)}\,da,\\
h(xk)&=\int f(a)\,\overline{f(k^{-1}x^{-1}ag)}\,da.
\end{aligned}
$$
Since the twist is the identity, these are the two translations in
`HeckeData.HasBound`. The open finite level fixing $f$ on the left
therefore fixes $h$ on both sides. In particular it supplies the open
right stabilizer required for adelic smoothness.

Let $B$ be the original coefficient space at infinity. For each $a$,
the first integrand as a function of $k\in K_\infty$ belongs to $B$.
The second belongs to a finite-dimensional space $V$ containing the
conjugates of elements of $B$. The lemma `conj_bound` constructs $V$
as the complex span of finitely many real generators of the image of
$B$ under conjugation. For fixed $k$, the integrands are continuous in
$a$ and have compact support, from the factor $f(k^{-1}a)$ or $f(a)$.
Thus `InductionStages.integral_mem` preserves each bound under integration.
The sum $B+V$ and the original finite level give one common bound.
