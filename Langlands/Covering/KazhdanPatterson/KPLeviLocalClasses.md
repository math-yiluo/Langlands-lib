# Local conjugacy classes on rational Levi elements

Mezo, *Comparisons of general linear groups and their metaplectic coverings I*,
§9, pp. 132–133, uses simultaneous local conjugacy for the rational elements
of a standard Levi. `KPLeviClass.localClasses` assigns the tuple of block
classes after extension to each field in a family. `localRange` restricts to
tuples attained by a single rational element. This includes the case of the
completions at a nonempty set of places.

Over an infinite ground field, `kp_isConj_map_iff` identifies conjugacy of two
matrices in the general linear group with conjugacy after extending scalars
to any field. The proof uses `matrixEquivTensor` to identify entrywise scalar
extension with the canonical inclusion of matrices into the tensor product,
then applies `isConj_of_isConj_tensorProduct` to the units of the matrix
algebra. Thus for a nonempty family one coordinate suffices to recover every
rational block class. Conversely, conjugacy maps to conjugacy at all places.
This gives `KPLeviClass.localEquiv` between rational classes and `localRange`.

In the setting of `KPPrimaryLevi.powerClassEquiv`,
`KPPrimaryLevi.localClasses_pow_eq_iff` proves a form of Lemma 9.1 for
rational elements primary in every block. The powers have identical local
classes exactly when a unique tuple of rational $n$th roots of unity makes
the original local classes coincide after multiplication by the associated
block scalar. The proof descends and applies `KPPrimary.isConj_pow_iff` and
`KPPrimary.rootScalar_injective` independently in each block.

Finally `KPTraceCoverData.hasSum_localClasses_of_power` transports
`hasSum_primaryLevi_of_power` across `localEquiv`. It retains the linear
convergence, support and scalar orbit identity assumptions, with both sums
indexed by the rationally attained local tuples.
