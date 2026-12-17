# Twisting quotient objects over varying test schemes

The action of the classifying stack in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §2.2, p. 31, varies with the test scheme over the
invariant base. `SectionTwistArrowsStatement` spells out the arrow laws
for that construction in the setting of an action with a section. Write
$J$ for the stabilizer on the section. Assume $J$ is commutative and the
comparison from the pullback of $J$ to the stabilizer is equivariant.

For a map $i:X\to Y$ of tests over the invariant base, an arrow of torsors
is an isomorphism to the restriction along $i$ of the torsor over $Y$.
The quotient groupoids use the analogous convention, with the equivariant
map respected. `SectionTorsorTwist.along` evaluates such a torsor arrow
on points and projects to the original torsor over $Y$.
`SectionTorsorTwist.IsArrow` says that sending a balanced pair to the
target twist gives the same result as first sending its two entries to
their targets and then taking their balanced image.

For any given twists of two pairs of objects at the prescribed parameters,
a $J$-torsor arrow and a quotient arrow over $i$ induce a unique arrow of
twists with this property. Over an identity it is exactly the condition
`IsMap` after composing with the identity comparisons. Over two composable
maps, the composite with the reindexing comparisons satisfies the same
condition for the composite inputs. Thus the arrow laws account for the
canonical isomorphisms between iterated and direct pullbacks. Existence of
the twists themselves is the separate `SectionTorsorTwistStatement`.
