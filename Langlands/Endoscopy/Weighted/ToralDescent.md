# Descent over a varying coefficient field

Let $T\to M$ be a homomorphism over $F$ with $T$ a torus split over
$\Omega=F^{\mathrm{sep}}$, and let $e$ be a chart of its geometric characters.
`toralCoordinate.chartVector` takes the linear lift of `ToralRealization`
and applies the differential of this homomorphism. This single linear
map over $\Omega$ can be used for all the extensions below.

Let $E$ be an extension of $F$ and fix an $F$-isomorphism
$j:\Omega\to L=E^{\mathrm{sep}}$. Suppose the upper tuple $Y$ of character
values satisfies
\[
Y(e^{-1}(j^{-1}\tau j)e(\chi))=\tau Y(\chi)
\]
for every $\tau$ in the absolute Galois group of $E$ and every $\chi$.
Here the automorphism in parentheses acts on geometric characters.
For affine $T$ and affine locally finite type $M$, `toralCoordinate.descend`
gives a Lie vector of $M$ with coefficients in $E$ whose image over $L$
is the transport by $j$ of the chart vector for $j^{-1}Y$.

Indeed, `chartVector_fixed` uses the equivariance condition to apply
`lift_fixed` to each restricted automorphism. Transport commutes with the
differential of $T\to M$, so the resulting vector over $L$ is fixed by
the full upper Galois group. In `descend_fixed` finite natural Lie
coordinates over $F$ convert this action into the coordinatewise Galois
action. Each fixed coordinate lies in the image of $E$, and the inverse
coordinate map over $E$ recovers the required vector.
