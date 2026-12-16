# Splitting the block scalars over local Levi factors

`KPLeviClass.ScalarSplitting B` specifies a finite list of factors, each using
some of the blocks of `B` with one distinguished block. It requires that the
map taking real coordinates to their differences from the distinguished
coordinates be onto the product of the corresponding spaces of differences,
with kernel the constant vectors. The factors may use different fields.

The motivation is the splitting of relative scalar sums in Mezo, *Comparisons
of general linear groups and their metaplectic coverings I*, §6, Proposition
6.2, pp. 122–123. This formulation treats a finite family at once under the
explicit hypotheses on real differences. It separates this calculation from
the construction of local orbital integrals and the proof that those
hypotheses hold for terms with nonzero splitting coefficient.

For `ScalarSplitting.solve`, lift each nonpivot coordinate vector to a real
function. The level set of its endpoint separates that endpoint from its
pivot, and cuts no other pair. Assign the desired group value on that level
set and one elsewhere. Multiplying these functions solves the difference
equations multiplicatively in any commutative group. For injectivity, the
indicator that the quotient of two solutions differs from one belongs to the
real kernel. Normalization at a single global block forces it to vanish.

`rootEquiv` thus identifies tuples of roots of unity modulo the global
diagonal with the product of local tuples modulo their own diagonals, given
isomorphisms of the groups of roots. `tsum_restrict` reindexes the finite
sum by this equivalence and distributes the product. In `tsum_localize` the
field homomorphisms induce the isomorphisms because the global field contains
a primitive root. Invariance under simultaneous division by a root in each
factor removes the local normalizations on the global side of the formula.
