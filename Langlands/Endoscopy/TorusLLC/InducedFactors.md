# Testing characters of induced tori on single Weil restrictions

`TorusLLC.induced_character_ext` gives a criterion for two complex characters
of the group $P(F)$ of rational points of an induced torus to be equal.
It suffices that they agree after pullback along all morphisms
$\operatorname{Res}_{E/F}\mathbb G_m\to P$ for $E$ a finite subextension of
the chosen algebraic closure. No topology is needed. This is useful for
`IsInducedNormalized`, whose evaluation rule is stated on these single-field
Weil restrictions.

## Factor maps

For a finite family of finite extensions $B_i/k$, `WeilGm.factorTensor`
distributes the tensor product $(\prod_i B_i)\otimes_k R$ over the factors
by commuting the arguments, applying `Algebra.TensorProduct.piRight` and
commuting back in each coordinate. The proof of `factorTensor_natural` checks
compatibility with maps in $R$ on pure tensors and then uses additivity.

The point functor `WeilGm.pointsEquiv` identifies points over a test scheme
with the units of this algebra for $R$ the ring of global sections. Applying
the tensor equivalence on units thus gives `WeilGm.factorPoints`. Its
naturality follows by naturality of the two comparisons. `includePoints`
inserts a point in one coordinate and the identity everywhere else.
Precomposition preserves the identity, so this construction is natural too.
`GroupScheme.homOfPoints` realizes it by the morphism `WeilGm.includeFactor`,
whose action on all test points is `includeFactor_points`.

## Character criterion

Use the finite Galois splitting field in `IsInducedTorus` and
`WeilProductRestriction.exists_weilGm_iso` to write $P$ as the Weil restriction
from a finite product of intermediate fields. An embedding of the splitting
field in $\overline F$ and `WeilProductRestriction.mapWeilGmIso` replace those
fields by subfields of the chosen closure. Each `includeFactor`, followed by
the inverse isomorphism, is one of the morphisms in the criterion. After
transport to the product of the point groups the characters therefore agree
on every tuple supported at a single index. The proof removes one coordinate
at a time by multiplication by such a tuple's inverse, with the identity tuple
as base case. Finally the transport is surjective, giving equality on $P(F)$.
