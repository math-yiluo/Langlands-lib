# The connected compact group as a real reductive group

`RealReductiveGroup.compactModel` equips the identity component of the
maximal compact subgroup $K$ with a real reductive structure in the same
ambient algebra. This internal construction lets compact Cartan theory
be applied to the compact directions alone.

The equation $x^\dagger x=1$ holds throughout the polynomial envelope
of $K$ by `mul_eq_one_polynomialEnvelope`. Hence the envelope in the
original group is exactly $K$. Apply `reductiveOfOpenEnvelope` to $K$
and take the identity component. The resulting embedding in the units
is the original one restricted to this subgroup. Every element belongs
to the new maximal compact subgroup.

Taking the identity component preserves the Lie algebra. By
`compactLieAlgebra_eq_map_realKAlgebra`, it is the image in the ambient
algebra of the original real compact algebra, so every direction is
skew under the involution. `compactModelReal` expresses this identification
as a real Lie equivalence. Extension of scalars followed by
`kAlgebraComplexificationEquiv` gives the complex Lie equivalence
`compactModelComplex`. Finally `exists_compactModel_cartan` transports
an abelian Cartan containing a prescribed real compact element through
the real equivalence.
