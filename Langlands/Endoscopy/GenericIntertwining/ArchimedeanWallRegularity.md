# Removing a pole using a weaker norm

For a curve $f$ in a complex topological vector space $E$, `Wall.HasPoleBound f a`
means that on a punctured neighbourhood of $a$,
$$
 (z-a)^n f(z)=g(z)
$$
for some natural number $n$ and some $E$-valued $g$ weakly holomorphic on
an open neighbourhood of $a$. All continuous linear functionals on $E$ use
the same neighbourhood and numerator. The value $f(a)$ is irrelevant.

The intended application is the meromorphic integral multiplied by
$\gamma_A(0)/\epsilon(1/2)$ in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 p. 25 and Appendix A.6 p. 151. Here $z$ is the transverse variable
of one wall, $f$ is the image of a fixed smooth section in a fixed smooth
picture, and the weaker norm is the compact $L^2$ norm. This is a general
analytic ingredient. It does not establish the bound for those integrals.

## Scalar operations

`of_weak` takes $n=0$. `congr` changes the curve by equality on a punctured
neighbourhood. `smul` multiplies the numerator by a holomorphic numerator
for a meromorphic scalar and adds the two exponents. `of_denominator` allows
any analytic scalar denominator with nonzero germ, by multiplying by its
meromorphic reciprocal and using isolated zeros.

## Removal in the original space

Suppose $E$ is complete with topology given by continuous complex seminorms
and $J:E\to H$ is a continuous linear injection into a Banach space.
`HasPoleBound.remove` assumes $\|Jf(z)\|\le C$ eventually along any nontrivial
filter tending to $a$ through points distinct from $a$. It gives a single
extension of the punctured germ such that all its continuous linear tests
are analytic at $a$ and its image under $J$ is norm analytic there.

For the division step take a weakly holomorphic $g$ on an open neighbourhood
of $a$. For each continuous seminorm $p$ the separated completion in $p$
gives a continuous linear map $T$ into a Banach space with $\|Tx\|=p(x)$.
`Langlands.Analysis.analyticOnNhd_of_dual_differentiable` makes $Tg$ analytic,
so the difference quotients of $g$ are Cauchy for each seminorm. Completeness
gives their limit in $E$. Every continuous linear test of this limit is the
corresponding scalar derivative. If $g(a)=0$, adjoining the limit to
$g(z)/(z-a)$ gives a weakly holomorphic curve by `Complex.differentiableOn_dslope`.

For $n>0$ the bound gives $Jg(z)\to0$ along the chosen filter. Analyticity
of $Jg$ and injectivity of $J$ force $g(a)=0$. Division reduces $n$ by one.
At exponent zero the numerator itself is the desired extension.
