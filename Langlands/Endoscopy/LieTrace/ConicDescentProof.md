# Descent of Fourier cone support to smaller reductive Lie algebras

`Langlands.Endoscopy.LieTrace.conicDescent` proves `ConicDescentStatement`.
Fix the character, the nondegenerate invariant symmetric pairing and the
additive Haar measure on a reductive Lie algebra $Y$ over a nonarchimedean
local field of characteristic zero. Assume `Criterion` for that character
on every smaller dimension. Let $D$ have the global inner covariance
`InnerActions`, and suppose it kills Fourier transforms of tests vanishing
on the rational triple cone, which includes zero.

We use a basis to give $Y$ an ultrametric norm inducing its module topology.
The common descent argument is `ConicDescent.density` in
`ConicDescentSlice`. For an orthogonal splitting $Y=P\oplus H$ about a
point $s$ commuting with $H$, the local chart and linear box comparison of
`ConicDescentChart` and `ConicDescentBoxes` give a distribution on $H$.
`ConicDescentActions` gives the required local covariance. The Fourier
argument of `ConicDescentFourier` gives the conic test condition as soon as
the intersection of the ambient cone with $H$ is contained in the cone of
$H$. The lower-dimensional hypothesis applies at zero on $H$, and lifting
the resulting density gives a density at $s$ for $D$.

## Nonzero centre

Take $s=0$, $P$ the centre, and $H$ the derived ideal. Reductivity gives
complementarity and a nondegenerate Killing form on $H$. The positive
dimension of $P$ gives the strict dimension drop. Invariance makes the
splitting orthogonal. The ambient cone lies in $H$ and restricts to its
triple cone by `cone_killing`. Since the centre is orthogonal to the
ambient cone, Fourier support gives translation invariance along $P$ by
`translation`. This supplies the chart and proves density at zero.

## Zero centre

For $x$ off the cone, use the rational adjoint Jordan decomposition
$x=s+n$ from `exists_adjointJordanDerivedCentralizerRemainder`. The
semisimple operator $\operatorname{ad}s$ is nonzero by `jordan_nonzero`.
Its kernel $H$ is a reductive centralizer of strictly smaller dimension,
and its image $P$ is a complement orthogonal to $H$ by invariance. The
cone inclusion is `cone_centralizer`. Negate a linear section of
$\operatorname{ad}s$ onto its image to get $[j(p),s]=p$. This supplies the
exponential chart and hence density at $s$.

The remainder belongs to the derived ideal of $H$ and is adjoint-nilpotent
there, so it belongs to the rational triple cone of $H$. If $n=0$ the
conclusion follows immediately. Otherwise lift its triple to $Y$. The
weight action for $t\ne 0$ fixes $s$ and sends $n$ to $t^2 n$. For some
$t$ sufficiently close to zero the image of $x$ lies in the open set where
we have a density at $s$. By covariance the pushforward of $D$ is the
given scalar multiple of $D$. Multiply the density by this scalar and
transport it by the inverse action, changing the Haar normalization by
`changeHaar`. This gives density at $x$.
