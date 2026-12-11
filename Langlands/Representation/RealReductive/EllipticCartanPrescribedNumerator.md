# The prescribed numerator on an elliptic Cartan

Let \(P\) define the ambient ρ-cover and \(Q\) be the positive system whose
restriction gives the compact Cartan formula in the identity component of
\({}^0G\). The definition `identityComponentCartanNumeratorSign` multiplies
the compact Cartan sign \((-1)^{(\dim\mathfrak p-\dim\mathfrak a_G)/2}\) in that
component by the sign \((-1)^{|Q\setminus P|}\) of the change of positive system.

The theorem `hasPrescribedIdentityComponentCartanNumerator_of_compactCartanFormula`
starts from the compact Cartan character formula for the restriction of the
differential of a genuine ambient character \(\eta\). The Cartan component
equivalence makes each point of the restricted cover lie over a Cartan
exponential. The differential formula on exponentials identifies the lift of
the identity Weyl term with \(\eta\). The other lifted terms are its Weyl
translates by `liftIdentityComponentCartanCharacter_eq_weylMap_of_connectedComponent`.

The Weyl determinant on the compact Cartan equals the determinant on the
original Cartan. Since the representative lies in the identity component,
`ellipticCartanWeylSign_of_mem_connectedComponentOfOne` identifies that
determinant with its imaginary signature. Transferring the denominator from
\(Q\) to \(P\) gives the sign above, which is nonzero. The compact Weyl quotient
is isomorphic to the subgroup of the ambient Weyl quotient represented in the
identity component, so reindexing yields the required alternant.
