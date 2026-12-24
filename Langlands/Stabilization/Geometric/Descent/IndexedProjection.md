# Central projection on one unipotent component

Fix a global central extension with kernel $Z$, a character of $Z$,
a set $S$ containing the archimedean places, levels hyperspecial outside
$S$ and a component $l$. This is the projection of Arthur, *A stable
trace formula I. General expansions*, §2, (2.6), on the unipotent rows
used in *A stable trace formula II. Global descent formulas*, §1, (1.4).
The raw function takes a representative and its quotient measure.
`Ratios.coefficients` evaluates it on the chosen pure unipotent points
with the specified measures. `Ratios.row` uses these scalars and their
orbital integral ratios to form the terms before central projection.

For such a point the tagged class of its unipotent factor is $(l,b)$,
where $b$ is its index (`factorClass`). Conversely, for any rational
representative in the unipotent block at the localization of $l$, the
component must be $l$ by injectivity of localization on components.
Dividing out its semisimple part gives a rational unipotent point by
`RationalOrbit.normalize_outside`, proving `covers_factorClass`.

Assume finiteness of the indices, that their representatives meet the
levels, and `UnipotentCentralProjectionStatement`. Only its first part
is used. At a given label, `Ratios.expansion` uses the subtype of indices
with that label. Equality of tagged classes characterizes equality of
simultaneous classes. This gives uniqueness, and the converse construction
above gives coverage since simultaneous classes have the same orbital
label.

`Ratios.projectsAt` applies `RawInvariant.Projection` to these very rows.
The unit stabilizer has order one, so the sum is the filtered sum of the
raw coefficients times their orbital ratios. `Ratios.projection` obtains
`RowProjection` by using this calculation at the admissible elliptic
labels, given the elliptic input conditions and ellipticity of the
identity for nonzero raw coefficients.
