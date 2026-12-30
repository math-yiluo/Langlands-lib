# Smooth charts for bundles under powers of the restriction of units

`Langlands.Ngo.Hitchin.unitPowerBunAtlas` proves `UnitPowerBunAtlasStatement`.
Let $X$ be proper over a field $k$ and $p:Z\to X$ finite, flat and locally of
finite presentation. Suppose the smooth affine commutative group $J$ over $X$
represents the units on $Z$ and $K$ has power coordinates indexed by a finite
set $I$ with factors $J$. The goal is a smooth surjective scheme atlas for the
stack of $K$-bundles, locally of finite type over $k$.

## A single restriction of units

For a parameter scheme $S$, `UnitRestriction.familyEquivalence` applies
`unitTorsorStatement` to $Z_S\to X_S$. Together with `GmFrame.gmFrameEquivalence`
it gives the equivalence `UnitBun.realize` from line bundles on $Z_S$ to torsors
on $X_S$. The point formulas give canonical framings as in `UnitBunFrames`.

Let $L$ over $Z_U$ give a Picard chart and let $P$ be its realization. For any
test torsor $Q$ on $X_T$, take the inverse image $M$ under the equivalence at
$T$. Transport the canonical framing by the inverse counit to frame $Q$ by $M$.
For each scheme over $T$ the point fibre consists of a map to $U$ together with
an isomorphism between the pulled-back objects. `Framing.points` keeps this map
and uses `Framing.arrows` to transport the isomorphism, since all arrows of both
groupoids are invertible. The general lemma `comparePoints_natural` reduces
compatibility with restriction to equality on the underlying arrows of the
isomorphisms. The lemma `arrows_natural` of `UnitBunFrameNaturality`
supplies this equality. After the iterated slice
identification and the Picard universe lift they give `Framing.presheafIso`.
Consequently every representing scheme for the Picard fibre, with its smooth
surjective map to $T$, also represents the bundle fibre. `atlas_of_picard` keeps
the chart scheme $U$ and its local finite type property.

The composite $Z\to X\to\operatorname{Spec} k$ is proper by finiteness of $p$
and properness of $X$. Thus `Langlands.AlgebraicGeometry.Picard.fieldPicardStackAtlas`
provides the Picard chart used in `UnitBun.atlas`.

## Finite powers

`UnitPower.restriction` realizes $K$ as the units on the disjoint union of
$|I|$ copies of $Z$ over $X$. This map is finite by `UnitPower.finite_copies`.
Flatness and local finite presentation hold on each summand and are local on
the source. The lemmas `PowerCoordinates.affine` and `PowerCoordinates.smooth`
supply the hypotheses on $K$. Applying the single-cover argument to that map
proves the assertion for every finite $I$, including the empty index type.
