# Taylor series of holomorphic stalks in regular coordinates

`complexHolomorphicStalkTaylor` identifies the holomorphic stalk at a point
of a regular chart with the convergent power series ring in coordinates
centered at that point.

The stalk and the series ring both map to the ring of germs of scalar
functions at the coordinate origin. The stalk map uses the chart inverse
and restriction of sections to neighbourhoods of the point. Pulling back
along the chart shows that sections giving equal germs agree on a common
open neighbourhood. The series map uses evaluation and is injective by
uniqueness of the power series of an analytic germ.

The two images coincide. A holomorphic section becomes analytic in the
chart and hence admits a convergent expansion. Conversely, evaluation of
a convergent series is analytic near the origin. Pulling it back gives a
holomorphic representative on an open neighbourhood of the point. The
identification supplies the local rings for the Taylor coefficient
criterion for closedness of relations.

`continuous_complexHolomorphicStalkTaylorCoeff` identifies the coefficient
of a section's germ with the coefficient of its coordinate representative.
The continuous coordinate map and the iterated Cauchy estimate give
continuity of this coefficient on the space of sections.

[Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
