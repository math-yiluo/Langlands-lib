# The level and Iwasawa decomposition of the unitary chart

`CentralSimpleUnitaryData.UnitaryChartIwasawaStatement c` concerns the local
unitary group attached to a central simple unitary datum. Its chart level is
the inverse image of the similitude chart level in the kernel of the
multiplier. The proposition says that this level is compact and open, and
that at an unramified prime every local unitary point can be moved into the
chart Borel subgroup by right multiplication by an element of the level.

These are consequences of the similitude chart results
`KottwitzUnramified.chartLevelCompactOpen` and
`KottwitzUnramified.Satake.exists_mul_mem_borel`. The Iwasawa assertion uses
the torus decomposition into a cocharacter point and an integral torus point
to pass from similitudes to multiplier one.
