# Regular torus chart of the neutral centralizer

At the regular marked point in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §5.5 and Proposition 5.5.1 (p. 98), a choice of toral
lift and splitting frame identifies the centralizer with the fixed torus.
The neutral and full models in Proposition 4.10.3 (p. 72) use the same
identification there. `NeutralTorusChartStatement` states the compatibility
needed for their cocharacter maps.

Let \(J\) be a smooth commutative group scheme over the coefficient space
and let \(i:J'\to J\) represent its relative identity component. Suppose
that the fibres of \(J\) over the specified regular open are geometrically
connected. On each test scheme mapping into that open, composition with
\(i\) is bijective on sections. Consequently every `RegularTorusChart`
for \(J\) gives a unique chart for \(J'\) with identical character values
after composing sections with \(i\). The full chart is supplied as data.

This auxiliary statement uses all tests over the regular open, including
the overlaps on which modification transitions are defined. Neither the
geometry of the curve nor a degree bound is used in its formulation.
