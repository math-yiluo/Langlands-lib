# Geometric connectedness of the restriction of units

Suppose $p:X\to Y$ is proper and the functor of units on $T\times_Y X$
is represented by a commutative group scheme $J$ over $Y$ via a
`UnitRestriction p J`. Then `UnitRestriction.geometricallyConnected`
proves that $J\to Y$ has geometrically connected fibers. This applies
in particular to restriction of the multiplicative group along a finite
locally free cameral component projection.

For any function on $T\times_Y X$, `UnitRestriction.unitOpen` is the
complement in $T$ of the image of its nonunit locus. By `range_unitOpen`,
a test morphism over $Y$ lands in this open exactly when the pulled back
function is a unit. This construction uses properness alone.

For an irreducible test scheme $B$ over $Y$ and two units $a,b$ on
$B\times_Y X$, form $(1-t)a+tb$ over the affine line over $B$.
Properness makes the image of its nonunit locus closed in that line.
The complement is preconnected because the line is irreducible.
`everywhereOpen_pullback` and the basic open of a function show that
both the zero and the one sections land in this complement. The unit
there gives a point of $J$ specializing to the prescribed two points by
naturality. This is `UnitRestriction.interpolate`.

Over a one-point base, interpolate between the identity and each point
of $J$ over its residue field. The preconnected image contains both
underlying points. Thus the identity component is the entire space.
Apply the result after each field base change using
`UnitRestriction.baseChange`.

The interpolation is an elementary auxiliary argument for the induced
group in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6, used in
the proof of *Le lemme fondamental pour les algèbres de Lie*, Proposition
4.10.3. Representability is a hypothesis here.
