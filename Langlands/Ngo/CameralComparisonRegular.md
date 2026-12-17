# Uniqueness and the isomorphism over the regular locus

`Cameral.IsComparison.unique_regularIso` derives the uniqueness and
regular isomorphism assertions of `CameralComparisonStatement` from the
normalization property of a proposed comparison. It uses the same
hypotheses on the group, its pinning, the characteristic, the adjoint
action, the characteristic map and the Kostant section.

Write $R$ for the invariant ring, $B$ for the toral algebra and $d$ for
the discriminant. For an $R$-algebra $A$ on which $d$ is a unit,
`regular_extension` first passes to $A\otimes_R B$, which carries a
tautological toral lift. This is faithfully flat by `toralCoverFree`.
The lift has a toral tangent vector, and `exists_faithfullyFlat_conjugator`
provides a further faithfully flat extension with a transporter to the
section. The composite is faithfully flat and the chosen lift on it
induces the original structure over $R$. By `IsComparison.split` the
comparison is bijective and all normalized comparisons agree there.

`comparison_descent` gives both properties on $A$, using injectivity of
coefficient extension on the fixed Weil restriction for injective maps
of test algebras. The componentwise bijectivity yields `IsRegularIso`.
Finally `toralDiscriminant` gives regularity of $d$ in $R$ and
`flat_coordinateAlgebra_regularCentralizer` gives flatness of the
coordinate algebra of the centralizer. Thus `comparison_ext` extends
agreement from the principal open to all tests.
