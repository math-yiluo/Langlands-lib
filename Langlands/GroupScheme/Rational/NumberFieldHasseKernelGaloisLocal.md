# Local triviality from Galois coboundaries over the algebraic closure of a completion

The module `Langlands.GroupScheme.NumberFieldHasseKernelGaloisLocal` proves the converse of the
local comparison in [NumberFieldHasseKernelGaloisLevel](NumberFieldHasseKernelGaloisLevel.md):
a Galois coboundary condition over the algebraic closure $\bar K$ of a field $K$ over $F$ implies
triviality over $K$.

## A finite level inside the algebraic closure

Let $E/F$ be finite with an embedding into $\bar K$, and $x \in G(\bar K)$ for an affine group $G$ of
finite type over $F$. `exists_fixing_field` constructs a finite normal extension $M$ of $K$ inside
$\bar K$ containing the image of $E$ and fixed-point-wise determining $x$: the normal closure
(`IntermediateField.normalClosure`) of the field generated over $K$ by the images of a basis of
$E$ and the values of the coordinates of $x$ on a finite set of algebra generators of the
coordinate ring. An automorphism fixing $M$ fixes these coordinate values, hence all coordinates
(`AlgHom.ext_of_adjoin_eq_top`) and the point (`GaloisPoint.coordinates_conjugate`).

## Points along towers

`relativeExtend_trans'` composes extensions of points along a tower of fields, and
`relativeExtend_conjugate_of_commutes` says that extension of points intertwines an automorphism
$\sigma$ of $M$ with any automorphism of the larger field extending it. Both follow from the
coordinates of points.

## The converse

`isTrivial_of_galois`: let $\theta$ be a cocycle on the cover of a finite Galois extension $E$ of
$F$, embedded in $\bar K$, and suppose that for every $\sigma \in \operatorname{Gal}(\bar K/K)$ the
extension to $\bar K$ of the value of $\theta$ at the restriction of $\sigma$ to $E$ is
$x\,\sigma(x)^{-1}$. Then $\theta$ becomes trivial over $K$. With $M$ from `exists_fixing_field`,
the point $x$ descends to $x_M \in G(M)$. By the published
`GaloisCocycle.isTrivial_baseChange_of_scalarExtension` it suffices that the scalar extension of
$\theta$ to the finite Galois cover $\operatorname{Spec} M \to \operatorname{Spec} K$ is trivial, and
by `isTrivial_iff` that its values are the Galois coboundary of $x_M$. Through
`scalarExtensionPointsEquiv` and `value_scalarExtension` this is checked after extension to
$\bar K$, lifting $\tau \in \operatorname{Gal}(M/K)$ to $\bar K$ with `AlgEquiv.liftNormal`.

## Auxiliary facts for the surjectivity

`exists_level_of_isLocallyConstant`: a locally constant Galois cocycle with values in $G(\bar F)$
is trivial on the fixing subgroup of a finite Galois subextension (the fibre over $1$ is open).
`eq_one_of_isAlgClosed`: every automorphism of the algebraic closure of an algebraically closed
field of characteristic zero is trivial (`IsSepClosed.algebraMap_surjective`).
