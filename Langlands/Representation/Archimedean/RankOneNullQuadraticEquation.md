# The weak quadratic equation on a null orbit box

Suppose a distribution on an open slice solves the eigenvalue equation for a
constant quadratic operator minus a smooth scalar potential. Assume the
quadratic operator splits in linear coordinates into a central Laplacian and
$k(4\partial_u\partial_v+\partial_y^2)$. Suppose also that the normalized
pullback to the positive null chart factors through integration over the
orbit box in $(u,y)$. Then `rankOneNullQuadraticEquation` gives the same
eigenvalue on the factor, with test operator

$$
k(4q\partial_q^2+2\partial_q)+\Delta_Z-a(Z,q),\qquad q=uv+y^2.
$$

Here `rankOneCentralLaplacianTest` differentiates in $Z$ at fixed $q$. The
potential $a$ is `rankOneNullAveragePotential` for two smooth compactly
supported profiles of joint mass one with respect to $du\,dy/u$. Its
smoothness follows locally by inserting a radial cutoff equal to one, then
integrating a smooth compactly supported test. The central Laplacian and
multiplication by $a$ commute with multiplication by every power of $q$.

This is a distributional consequence of the null coordinate calculation
in `RankOneNullFiberAverage`. Apply the slice equation to a product of the
profiles and the radial test. Subtract the product with the central
Laplacian of that test. The difference stays supported in the chart, where
its normalized pullback is the wave term divided by $u$. Integration over
the orbit variables gives the radial transpose. The same change of variables
on the potential term gives the averaged multiplier.
