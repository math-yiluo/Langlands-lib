# Product tests and pointwise exponential germs on a covering group

`CoveringDecompositionStatement` is a test-space reduction for
[the covering chart](CoveringChart.md). It uses Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
VI.1.1, pp. 592–593, fixes the test space. VI.5.6, p. 699, uses the
exponential at the unipotent support. VII.5.9, pp. 831–832, multiplies
the local comparisons and identifies stable orbital integrals near the
identity. The pointwise test comparison below is an intermediate argument.

## The domain

For finite $V$, VI.1.1 takes the algebraic tensor product over **all**
$v\in V$, even when there are several infinite places. At a good set
of places the completion outside $V$ uses the fixed hyperspecial unit
factors. On the ordinary group these are the characteristic functions of
the subgroups. They do not give additional variables in `GroupFamily P`.
The image of an elementary tensor in functions on this family is
`pureTest P f`. The image of the algebraic tensor product is thus the
complex span `products P` of those functions.

`GroupTest` uses compact support on the local group. At finite places
it requires local constancy. At infinity `Plot` uses the regular
coordinates of rational points via `rationalCoeffEquiv` and the chosen
embedding of the completion into $\mathbb C$. Smoothness means smoothness
along such real plots, as on the Lie side of [NonstandardOrbital](NonstandardOrbital.md).
There is no additional restriction to finite compact types.

`GeometricCoefficients.Input.ordinary` supplies abstract orbital tests.
[The exponential chart](NonstandardExponential.md) gives an injective
realization as functions. `Algebraic.realized` requires that the actual
realization land in `products`. This is a separate identification with
the test convention of VI.1.1. Injectivity alone would permit other spaces.
The condition also works for a subspace. It requires no choice of a linear
section of any orbital quotient.

## Decomposition and support

`zeroGerm P` consists of functions vanishing along the exponential graph
near each nilpotent tuple. Thus functions are congruent when their
difference lies in `zeroGerm P`. The neighborhood is allowed to depend on
the tuple. The first assertion applies to any `Chart U P` admitting the
product extensions of `Chart.GermConditions.extend`, with separate local
exponential data. It treats each raw test whose realization lies in
`products P ⊔ zeroGerm P`, on either side of a presentation independently.
It asks for a finite linear combination of actual raw extensions with
remainder in this same pointwise kernel.

For a local `p : NilParameter A` (a parameter vanishing precisely on the
nilpotent cone), `LocalExponential` requires a map $e$ carrying smooth
Lie plots to smooth group plots at infinity and continuous at finite
places. Near every nilpotent, any point of the exponential graph above
$Y$ has group coordinate $e(Y)$. For each group compact $K$ there must
be a closed compact Lie set $L$ containing all $Y$ with $e(Y)\in K$ and
$p(Y)$ sufficiently close to zero. This uniform bound is what permits a
scalar cutoff in $p$ to produce compact support even along a noncompact
cone. Existence of the local maps and bounds is an analytic hypothesis.

The second assertion uses the original `r.model.C` and the parameters of
`T.germs`. It supplies `T.Decomposes` and compact support of every
realized test. Under `CoveringChartStatement` and `T.Products` it also
gives `CoveringGerm.Expands r T.near`. The stable vanishing premise is
used on the sum, so no individual term has to have vanishing orbital
integrals. `T.Decomposes` is precisely the field used together with
`T.Products` at the same occurrence of [DescentEndpoint.Charts](DescentEndpointCharts.md).
This passage leaves the representative, measures, weights and induction
bounds unchanged, including when a fibre has no occurrences.

## One and two infinite places

With just one real place the product at that place is the local function
itself. With two infinite places the larger space mentioned in the remark
on p. 593 would allow joint smooth functions of infinite tensor rank.
For example on $\mathrm{SL}_2(\mathbb R)^2$ put
$u(g)=\operatorname{tr}(g^t g)-2$, choose a smooth scalar cutoff $\rho$
compactly supported and equal to one near zero, and consider
\[
 (g_{11}-g_{22})\rho(u(g))\rho(u(h))\exp(u(g)u(h)).
\]
The cutoff bounds the matrix entries and the group is closed. The radial
factors are bi-invariant under rotations and the matrix entries span a
finite-dimensional space under left and right rotations. Conjugation by a
quarter turn in the first slot negates the function, so conjugation-invariant
orbital forms vanish on it.

On $g=\operatorname{diag}(e^t,e^{-t})$ one has $u(g)=4\sinh^2 t$.
In any neighborhood of the two zero Lie coordinates choose positive
diagonal exponentials with $u(g_i)=i\epsilon$ for $1\le i\le m$ and
$u(h_j)=j\epsilon$ for $0\le j<m$, taking $\epsilon>0$ sufficiently small.
After division by the nonzero row factors the values are
$(\exp(i\epsilon^2)^j)_{i,j}$, a nonsingular Vandermonde matrix.
A sum of $k$ separated products has rank at most $k$ on every such grid.
Taking $m>k$ rules out even pointwise agreement near the zero tuple.
This example explains the scope of the domain condition. It is a paper
calculation, separate from the Lean statement. No passage to a completion
or closure of a germ kernel is needed for the algebraic test space.
