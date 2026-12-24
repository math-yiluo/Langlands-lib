# Semisimple residue action on split objects

For a perverse sheaf $K$ on $U$ with Noetherian underlying space,
`heartResidueRepresentation b m K` is the
[residue Galois action](ResidueColumns.md) on the ordinary degree $m$
stalk at a geometric point over $b$. It is natural in $K$.

Let $F$ be an additive functor from an abelian category with
[length induction](../../Geometry/Perverse/FiniteLength.md) to this
heart. Suppose [every subobject](SupportProjector.md) of $A$ splits.
`SplitSubobjects.semisimple_image` proves semisimplicity of the action
for $F(A)$ if it holds for $F(T)$ for each simple retract $T$ of $A$.

The proof uses length induction on retracts of $A$. The zero object
has zero stalk. For a retract the inclusion of stalks is injective and
equivariant, which also gives invariance under isomorphisms. In the
extension step the middle term is a retract of $A$, so the inclusion
of the first term splits. The two ends are therefore retracts of $A$.
Applying $F$ and ordinary stalk evaluation to the splitting, the
retraction and the quotient map give an equivariant injection of the
middle stalk into the product of the two outer stalks. The splitting
identity proves injectivity. Products of two semisimple representations
and their subrepresentations are semisimple.

On a regular, locally Noetherian, irreducible smooth affine of finite
type and relative dimension $d$ over a finite or geometric field of
characteristic different from $\ell$,
`heartResidueRepresentation_semisimple_of_split` gives semisimplicity
at a generic point in degree $-d$ for $K$ with lisse cohomology and
split subobjects. Use the identity functor and the
[simple case](ResidueSemisimple.md). Lissity passes to retracts by
applying ordinary cohomology and the equivalence with adic sheaves,
using closure of adic lisse sheaves under retracts, and transporting
local freeness through the counit.

This supplies a semisimplicity criterion for the generic row in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.7, proof of
Proposition 7.7.4, pp. 129–131.
