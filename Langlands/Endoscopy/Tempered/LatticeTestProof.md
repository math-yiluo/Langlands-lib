# Fourier transform and averaging of the lattice test

`latticeTest` proves `LatticeTestStatement`. The character comparison is
the averaging calculation in S. Varma, *On a result of Moeglin and
Waldspurger in residual characteristic 2*, Lemma 5, PDF pp. 8–10. Here
the common phase and its trivial locus are given by `CommonPhase`.

## The test on the lattice

Let $c=dY(L)$. This number is positive and finite since $L$ is nonempty,
open and compact, so $c\ne0$ in $\mathbb C$. The function $y\mapsto
B(-z,y)$ is locally constant, since a self-dual bicharacter is locally
constant on $Y\times Y$ (the field `isLocallyConstant` of
`IsSelfDualBicharacter`). Multiply the characteristic test of the
clopen compact set $L$ (`Hecke.TestFunction.characteristic`) by it with
`Distribution.multiplyTest` and divide by $c$:

$$
\varphi(y)=c^{-1}B(-z,y)\mathbf 1_L(y).
$$

Then $\varphi$ is supported in $L$.

## The Fourier formula

By additivity of the bicharacter in its first argument
(`hB.map_add_left`), $B(x,y)B(-z,y)=B(x-z,y)$, so

$$
\widehat\varphi(x)
=c^{-1}\int_Y B(x-z,y)\mathbf 1_L(y)\,dY(y)
=c^{-1}c\,\mathbf 1_{L^\perp}(x-z).
$$

The second equality is `BicharacterFourier.Internal.bicharacterFourier_indicator`,
for the same Haar measure $dY$. Since $x-z\in L^\perp$ means
$x\in$ `dualCell hB L z`, the transform is the indicator of
`dualCell hB L z`: on the cell $c^{-1}c=1$, and off the cell both sides
vanish.

## Transport to the group

`GermDilation.transport` (in `Langlands.Endoscopy.Tempered.GermDilationProof`)
extends the transported test by zero: it gives $b$ with
`InChart e φ b`, that is, $b$ is supported in the target of $e$ and
$b(e(x))=\varphi(x)$ for $x$ in the source. If $b(g)\ne0$, then $g$
lies in the target, $g=e(e^{-1}(g))$, and $\varphi(e^{-1}(g))=b(g)\ne0$,
so $e^{-1}(g)\in L$ and $g\in e(L)$. On $L$ the values of $b\circ e$ are
$c^{-1}B(-z,x)$, the function $w$ of the hypothesis `CommonPhase`.

## Equality against invariant distributions

The private lemma `invariant_eq` proves $D(f)=D(b)$ for every
conjugation-invariant distribution $D$ whenever $f$ and $w$ have a common
phase, $b$ is supported in $e(L)$ and $b(e(x))=w(x)$ on $L$. Let
$a_i$ ($i\in R$) be the representatives. Compare the sums of the
conjugation pullbacks

$$
\sum_{i\in R} f(a_i g a_i^{-1}),\qquad \sum_{i\in R} b(a_i g a_i^{-1}).
$$

If $g\notin e(L)$, then no $a_i g a_i^{-1}$ lies in $e(L)$ by the
conjugation hypothesis of `CommonPhase`, so every summand of both sums
vanishes by the two support conditions. If $g=e(x)$ with $x\in L$, take
the character $\chi_x$ of `CommonPhase`; each $a_i e(x) a_i^{-1}$ is some
$e(u_i)$ with $u_i\in L$, so the two sums are
$f(e(x))\sum_i\chi_x(i)$ and $w(x)\sum_i\chi_x(i)$. If $\chi_x$ is trivial,
then $f(e(x))=w(x)$ by hypothesis. Otherwise
`Clifford.sum_character_val` gives $\sum_i\chi_x(i)=0$. Hence the two
summed tests are equal. Apply $D$, use
`Distribution.isConjugationInvariant_iff` to replace each summand by
$D(f)$ or $D(b)$, and cancel the nonzero order of $R$ in $\mathbb C$.
