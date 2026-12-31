# Ramified cancellation from the source and lower Levi tori

`PinnedLevi.GeometricTarget.LeviJordan` compares an exponential position and full transfer to a single matching representative in its source row. It specifies a Jordan pinning, a placement of that representative, and an equivariant identification of the original root pairings. For this identification it asks for the lower torus conjugation `LeviTorus`, agreement on the images of the fixed cocharacters in the quotient torus, and agreement of the parameter on simple coroot orbit sums with the endoscopic reading of the transfer.

The construction uses the following consequences of these comparisons.

* `quotient_char` uses `quotientIso_eq_iff` to recover the full character map from the restriction to the fixed lattice. `parameter` applies the norm criterion to extend simple orbit agreement to all coroot norms.
* Under `ReferenceEndoscopy`, `first` computes the first roots in the geometric field from the matching frame's ordinary centralizer cut. The finite root chart is extended to this field using the splitting of the matching torus.
* Under the additional twisted support statement, `neutral` obtains a signed witness for each Levi root from its fixed tangent vector using `SourcePlacement.signedLevi`. `DiagramLeviRoots.matched_of_signed` then supplies a matching root for every neutral Levi root. The argument needs no comparison between the torsion point of the finite chart and the Jordan factor of the target.

For a family with these data, finite representative type and neutral conjugacy, `levi_ramified` assumes ramification of the first pinned tori. It uses the rational chambers from the Jordan pinnings and the neutral roots above to obtain nontrivial compact multipliers and vanishing of the transferred sum. `CompactCovariance` gives the transformation of the Lie and weighted group terms on the same permutation of representatives. Given the torsion coordinates statement and absence of an integral position, `levi_cancellation` deduces the ramification hypothesis from the fibre in each source placement.
