# From flat neighborhoods to a support cover

This is a covering argument for the passage from pointed support to the unpointed comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 7.8.3 and §8.8.6. It constructs a [support cover](SupportRestriction.md) from separate local choices.

`FlatNeighborhood` at a point $x$ consists of a flat map $p:Y\to X$ with a chosen point over $x$, a finite type structure on $Y$ over an auxiliary field and preservation of the perverse heart by pullback along $p$. The latter is a separate hypothesis.

If $X$ is irreducible and $U$ is a nonempty open, the generic point of $X$ lies in $U$. Since flat morphisms are generalizing, it lifts along $p$ to a generalization of the chosen point. Thus `FlatNeighborhood.meets` gives a point in $p^{-1}(U)$. Given one neighborhood for each point of $X$, `FlatNeighborhood.cover` uses these inverse images as the test opens. The ambient scheme for each member is the chart itself. Its identity map has dense range.

`HasTransverseCapCharts.of_flat` fixes a smooth irreducible affine transverse open with the ordinary lisse data and transverse comparison at its finite points. At each point of the irreducible arithmetic base it assumes a flat neighborhood with [stable cap charts](StableCapChart.md) for the two restricted perverse families. Choosing such neighborhoods and using the cover above gives `HasTransverseCapCharts` for the arithmetic complexes. The auxiliary field is common to all neighborhoods.
