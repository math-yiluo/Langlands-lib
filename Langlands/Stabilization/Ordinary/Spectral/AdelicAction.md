# Extending an archimedean operator to ordinary adelic tests

Arthur, *A stable trace formula III*, §4, pp. 44, 46, uses archimedean
multipliers on Hecke functions. This module derives the passage from a
local operator to an adelic operator on the ambient ordinary tests of
`Langlands.TraceFormula.Ordinary.NormOneTest`. The proof works before
restriction to the norm-one subgroup or projection to a central character.

## Tests and levels

Write $A=G(\mathbb A_F)=M\times B$, with $M$ the product at infinity and
$B$ the finite adelic factor. Fix `TestCompacts` $D$. For an ordinary bound
$b$, `ArchAt` requires a continuous, plot-smooth, compactly supported function
$p$ on $M$ with both compact-subgroup rows
$k\mapsto p(k^{-1}a)$ and $k\mapsto p(ak)$ in the specified coefficient
space, for all $a\in M$. `PreservesArch` requires a complex linear operator
$T$ on functions on $M$ to preserve this condition for every $b$. Its values
on functions outside these test spaces do not enter the conclusion.

`archAt_slice` proves the condition for $f_y(a)=f(a,y)$ when $f$ satisfies
$b$ on $A$. In particular the support is bounded by the infinite projection
of the compact support of $f$. Define
$$
 (T_{\mathbb A} f)(a,y)=T(f_y)(a).
$$
`PreservesArch.action` makes this a linear endomorphism of
`D.ordinary.space`. `PreservesArch.hasBound` proves that the **same** $b$
works for the output. The infinite rows are controlled by the local
hypothesis. Finite left and right translations at the given level fix the
whole slice, and therefore its image. The open right level makes the slice
map locally constant, giving continuity of the output. Over the compact
finite projection of the support, only finitely many slices occur. Their
transforms have a common compact support bound by finite union. Off the
projection, linearity sends the zero slice to zero.

## Integrated action

Suppose $G$ is locally of finite type, $\pi$ is a complex representation of
$A$ on a normed space with continuous orbit maps, and for each archimedean
test and vector $u$ one has
$$
 \int_M T(p)(a)\pi(a,1)u\,da=c\int_M p(a)\pi(a,1)u\,da.
$$
Then `PreservesArch.integral` gives the analogous identity for
$T_{\mathbb A}f$ and $f$ with any adelic Haar measure. In the intended
Hilbert spaces the integrals are Bochner integrals. The proof expresses
adelic Haar as a scalar multiple of the transported product measure. The
integrands are continuous of compact support. Fubini puts the infinite
factor inside, where the local hypothesis applies to $f_y$ and
$\pi(1,y)u$. The same scalar $c$ comes through the outer integral.

The local preservation and scalar hypotheses are explicit. In particular
this construction does not supply the local multiplier theorem, identify
the scalar for any given representation, or establish descent to a space
with prescribed central character.
