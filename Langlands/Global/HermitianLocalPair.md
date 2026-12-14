# Local absolute continuity for the first two finite coordinates

`finiteFramePair` sends $(x,y,z)$ to $(x,y)$. For a normalized family of
Hermitian frame measures in the second-kind division case with unit
coefficient, `IsNormalizedFrameFamily.ae_local_pair` transfers any property
holding almost everywhere for the product of two copies of additive Haar
measure to the projected pair on each rational fiber, locally as follows.

Take a nonempty compact open $T$, a compact open additive subgroup $U$
and a compact $K\subseteq U$. Require that for a fixed $x_0$ all diagonal
trace differences $D(x)-D(x_0)$ lie in $L_y(U)$ when $x\in T$, $y\in K$,
using `finiteDiagonalTuple` and `finitePlaneLinear`. Then the property
holds for almost every frame in $T\times K\times U$ on that fiber.

The proof uses `absolutelyContinuous_middle` on each finite fiber to get
absolute continuity of the middle projection of the countable sum of
adelic product measures with unit coefficients. Weight this sum by the
rectangle indicator times a nonnegative smooth compactly supported real
factor. Intersecting the first two sets with clopen sets preserves the
hypotheses for `IsFrameKernelLimit.scale_planeRectangle`. Its scaling formula
supplies the hypothesis of `ae_of_weightedPair` with first measure equal
to Haar restricted to $T$. Thus the property holds almost everywhere at
positive weight. For the desired rational level take a real test positive
at a chart point. The positivity set has positive chart measure by Haar
positivity, so Fubini gives a real point there where the implication holds
almost everywhere on the finite fiber.
