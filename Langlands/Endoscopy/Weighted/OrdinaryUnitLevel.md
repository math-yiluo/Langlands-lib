# Ordinary compact levels at unit discriminant

Let $T$ be the rational torus of an ordinary chart, embedded in the Levi
and then in the ambient group. Write $K$ for its common character norm
kernel and $B$ for the inverse image of the ambient model subgroup.
Then $B\le K$ always.

Suppose the local field has prime characteristic $p$ prime to the order
of the Weyl group, the Lie family satisfies `Integral`, and the Levi root
set is closed under its root reflections. If the parameter is integral
with unit Levi discriminant and the ambient image of the distinguished
rational Lie vector lies in the model lattice, then `level_eq_of_unit`
gives $B=K$.

## Proof

The ambient embedding of $T$ is closed, so the inverse image of the
compact model subgroup is compact and hence lies in $K$.

For the other inclusion, first consider any integral Lie vector in an
orbit satisfying `RationalLie.IntegralOrbit`, with a maximal torus
representing its centralizer. Its common norm kernel is compact by
`reductionHaar`. Its image is compact and lies in the stabilizer by the
rational Lie stabilizer identification. The boundedness clause of the
integral orbit puts that image in the integral group.

Choose a toral model for the Levi. The lattice comparison for this model
shows that the distinguished vector lies in the Levi lattice. The unit
base locus criterion gives root valuations zero in the Levi, so
`integralOrbit_of_unit` supplies the required integral orbit. Apply the
preceding argument in the Levi and map through the integral inclusion
into the ambient model.

## Varying places

With uniform prime, Weyl order, integral family and root hypotheses as
in `cofinite_level`, it suffices to have the unit base locus and ambient
lattice conditions almost everywhere. This gives $K_v\le B_v$ outside
a finite set. Whenever this last bound holds almost everywhere,
`normEquiv` identifies the restricted products relative to $B_v$ and
$K_v$ by the identity on each coordinate. In particular it carries
`compactAdeles` onto the full product of the $K_v$.
