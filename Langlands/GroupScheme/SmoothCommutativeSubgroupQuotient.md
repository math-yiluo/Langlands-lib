# Quotients of commutative field groups by smooth closed subgroups

Let `G` be a finite-type commutative group scheme over a field and let
`N → G` include a smooth closed subgroup. The module constructs a smooth
fppf quotient by `N` with separated finite-type target and actual kernel
represented by `N → G`. This is the smooth commutative case of Milne's
*Algebraic Groups*, Theorem 5.14, printed p. 102, and its proof on p. 105.

The represented coset relation has arrows `(g, n)` from `g` to `gn`.
Its projections are smooth by smoothness of `N`. Its inclusion in the
square of `G` is closed because it is the inverse image of `N` under
the right difference map. `smoothRelationQuotient` gives an algebraic
space with a smooth surjective projection from `G` and this relation as
its kernel pair. Closedness of the relation descends from the square of
the smooth surjective presentation to the diagonal of the quotient.

`CommutativeCosetQuotient.groupSheafIso` gives the commutative group-valued
presentation of the same quotient sheaf. The scheme representability theorem
for separated commutative group spaces over a field then gives a separated
scheme locally of finite type. Its projection is smooth and surjective by
Yoneda, and quasi-compactness of the source gives quasi-compactness of the
quotient. Equality of images of two scheme points is exactly the original
coset relation. This yields `smoothCommutativeSubgroupQuotient`.

Finally, the descent construction on actual homogeneous quotients gives the
quotient group and its group projection. Normality holds by commutativity of
`G`. The kernel equality concerns the full scheme-theoretic kernel on every
test scheme.
