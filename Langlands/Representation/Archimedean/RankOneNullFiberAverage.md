# Fiber integration for the positive null orbit box

The measure-preserving identification of \(\mathbb R^2\) with the
two orbit coordinates gives the fiber integral as the iterated
interval integral. The product test vanishes off the orbit box,
so both integrations can be restricted to the same interval.

`rankOneNullOrbitMass` integrates the two orbit profiles with
the density \(du\,dy/u\). On a positive interval, multiplying
a normalized \(u\)-profile by \(u\) and using a normalized
\(y\)-profile gives orbit mass one.
`rankOneNullWeightedProductTest` includes the density in the test.
Its fiber integral is the base test times the orbit mass.

`ofReal_productFiberIntegralTest_rankOneNullWave` gives the
corresponding result for a test whose value on the box is
the null wave operator on an orbit product times the density.
The interval profiles vanish near the endpoints, including the
first derivative of the \(y\)-profile. The scalar null-coordinate
calculation therefore gives the radial transpose times the orbit mass.
