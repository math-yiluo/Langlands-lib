# One flat section determines the meromorphic coefficient comparison

The local coefficient in AGIKMS v3, §2.6, is a scalar comparison of two Whittaker functionals. For the reduction of §§2.1–2.3, `SingleFlatTest` allows that comparison to be checked on one flat section at parameters accumulating anywhere in a connected domain containing zero. The source value on this section must be nonzero at zero. Both analytic tests must transform by the same character on a set accumulating at zero, which can differ from the set used to compute the scalar. The source Whittaker space at zero must have dimension one.

Let \(J_z\) be the meromorphic common-Levi entry, \(c(z)\) the proposed meromorphic coefficient, and \(u_z,v_z\) the two tests. `SingleFlatTest.near` continues the equality on the chosen section to a punctured neighborhood of zero. The proof applies the identity theorem for meromorphic germs to the scalar evaluations.

For the other sections, `MeromorphicEntry.regularize_test` first multiplies by \(d(z)=zD(z)\), where \(D\) is the common analytic denominator of the entry. Each flat section has a finite expansion after multiplication by \(D\) away from its zeros. The extra factor \(z\) makes the expansion valid at zero regardless of the assigned value of \(J_0\).

Choose \(n\) so that \(z^nc(z)\) is analytic at zero. On the compact model consider the family of forms
\[
 z^n d(z) \bigl(c(z)v_z\circ J_z-u_z\bigr).
\]
This is analytic on each fixed vector. Equivariance follows from the intertwining property and the two character equations. With a regular action on the source compact picture, `RegularSubgroup.vanishes` applies to this family. Cancelling the common multiplier in the punctured germ gives `SingleFlatTest.relation` for every flat section.

Finally `SingleFlatTest.uniform` uses `CoefficientRelation.uniform` to get the equation simultaneously for every section on a punctured neighborhood of any interior parameter. This last step uses the common denominator again. The result is conditional on the stated analytic and representation-theoretic data and the scalar computation for the chosen section.
