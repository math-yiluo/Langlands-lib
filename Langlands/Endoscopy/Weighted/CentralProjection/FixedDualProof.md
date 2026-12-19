# Lifting fixed dual torus points

`Langlands.Endoscopy.Weighted.CentralProjection.fixedDual` proves
[FixedDualStatement](FixedDual.md).

On a coroot the pullback defining the dual action acts by the inverse
permutation of the indices. This gives fixedness after restriction,
and the evaluation identity follows from the definition of restriction.

Conversely, write \(n=|\Gamma|\), which is positive, and choose an
\(n\)-th root in \(\mathbb C^\times\) as a function of the value. Apply
it to the values of the given fixed character on the simple coroots.
These form an integral basis of the coroot lattice by `toWeightBasisInt`
on the flipped base. Extend the resulting character first by linearity
and then to the cocharacter lattice by
`Langlands.Topology.exists_complex_character_extension`.

The product over all translates of the extension is fixed since left
multiplication permutes the group. At a simple coroot each factor
evaluates to the same chosen root, by preservation of the base and
fixedness of the initial character. The product therefore has the
prescribed values on the basis. Equality there suffices by linear
extensionality with values in the additive version of the group of
complex units.
