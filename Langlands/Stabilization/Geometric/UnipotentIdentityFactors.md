# Extended product coordinates over the identity

For the unramified factors in Arthur, *A stable trace formula I*,
§§7 and 10, the product indexing for the extended basis is injective.
This module identifies its range over the identity part, including
indices outside the elliptic support.

`ordinary_at_identity` takes the rational orbit of the identity on
one component. The factorization of a rational unipotent orbit and
the orbital pairing law give an ordinary product over the identity.

`OrdinaryProducts.factors_of_part` works in any part containing an
ordinary product. It assumes ordinary product coverage on parts
containing extended products and linear independence of the added
ordinary orbital integrals. `SpansOrbital` places each of these
integrals in the span of `Y.I.stableOrbital ℓ` as `ℓ` ranges over
all bounded extended endoscopic labels in `Y.I.Stable` (Arthur's
$L^{\mathcal E}$). The subset `Y.I.stableClasses` plays no role in
this span. Apply transfer inversion at the given ordinary product.
An index in the support of its inverse row is an extended product by
`product_of_inverse_mem`, so ordinary product coverage holds on the
part. For an arbitrary extended index there, the other inversion
identity gives a nonzero entry of its transfer row. The corresponding
ordinary index lies in the same part and is therefore a product.
`product_of_entry` now supplies the extended factorization.

Uniqueness of the identity part and injectivity of the product map
give `identityFactors`, an equivalence with the pairs whose product
lies in this part. In particular `splits_iff` reduces the condition on
a stable source to existence of its image in the prescribed part.
