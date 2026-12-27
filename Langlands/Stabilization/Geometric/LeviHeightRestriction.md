# Restriction of measured orbital classes to the central height domain

In the passage from the products of Arthur, *A stable trace formula III*,
§3, pp. 39–41, (3.10)–(3.12′) to the Levi distributions, the argument of
an orbital integral can belong to the central height domain even though
the test is defined on the entire product. This module compares these two
integrals for the product normalization of quotient measures.

Let $D$ specify the measured local arguments and assume that $V$ contains
all infinite places. `HeightIndex` consists of those tuples of arguments
that lie in the central height domain $H$ of their component. For such
a tuple $x$, inclusion induces the homeomorphism
$$
 H_x\backslash H \longrightarrow M_x\backslash M
$$
of `inclusion`, where $M$ in this display denotes the full group of
points of that component. The central correction argument of
`LeviOrbitProduct` gives this homeomorphism. The product decomposition
for the source is the composite of inclusion with the product
decomposition for the target. Pushing the product of the local quotient
measures through the two inverse decompositions therefore gives measures
related by inclusion (`map_heightMeasure`).

`restrictHeight` takes an almost compact test from `fullSpace` to its
restriction. The pullback of its full orbital integrand under inclusion
is the orbital integrand of that restriction. Change of variables now
proves absolute integrability on the entire image of restriction and
equality of the integrals (`heightIntegral_restrict`). This argument
does not require a decomposition of the test into pure products.

`heightTests` takes this image as its test space, with the same measure
line and with the actual integrals at `HeightIndex` as evaluations.
The equality of integrals gives the kernel inclusion for `restrictClasses`.
This map of orbital quotients is surjective by lifting a representative,
and `restrictClasses_eval` identifies each of its values. No surjectivity
onto a separately specified space of height-domain functions is asserted.
