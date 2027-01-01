# Ambient disc coordinates for ordinary places

On a smooth curve over a finite field with chosen coordinates at all closed
points, let $H$ be a commutative group scheme and $D$ a system of
`OrdinaryPlaces` for $H$. Let $M$ be a group scheme on the curve.
`D.AmbientModels M` consists of the following data at each closed point $x$.

* The generic fibre of the disc model of $M$ is identified with the ambient
  group of the ordinary chart over $k(x)((t))$.
* There exists a universally closed map of underlying schemes from the disc
  model to the integral model of that ambient group. On the generic fibre it
  must induce the prescribed comparison with the integral model.
* A homomorphism from the disc model of $H$ to that of $M$ induces the
  ordinary chart's ambient homomorphism on generic fibres under the two
  identifications.

The second condition applies at every place. For the torus model we retain
the cofinite extension condition in `OrdinaryPlaces`.

Given cyclic branch choices $B$, each initial embedding makes the algebraic
closure of the ground field an algebraic closure of $k(x)$ by algebraicity
in a tower. `AmbientModels.point` uses `OrdinaryPlace.ambientPoint` with this
coefficient algebra, hence the same Laurent expansion as `D.point B`.
`point_integral` applies the comparison of integral points for a universally
closed map to the second condition. `point_embed` applies naturality of the
expansion to the generic square in the third condition. Together they give
`AmbientModels.coordinates`, the ambient coordinates for `D.coordinates B`
used in the construction of geometric disc charts.
