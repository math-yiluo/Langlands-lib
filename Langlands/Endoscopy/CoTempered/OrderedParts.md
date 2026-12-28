# The two support pieces from a splitting of the tempered restriction

`OrderedPartsStatement` gives a criterion for `AubertModel.Componentwise`
in the two-support case of AGIKMS, Proposition B.3.2 and Corollary B.3.3.
It is an internal consequence of the description of an `AubertPiece` in
`AubertComparisonStatement` and the opposite-induction comparison in
`OrdinaryInduction`. It applies in particular to the componentwise alternative
when comparing full inductions in the co-tempered scalar relation.

For an Aubert model \(M\) of two operators \(R,A\), split the restriction of
the tempered induction by two inclusions and retractions whose projections
sum to the identity. Transport these maps by the additive functor and the
given isomorphism of \(M\). This defines the two projections on the other
induction. Assume the following.

* \(A\) is nonzero and a group element exchanges the first transported
  projection with the second by conjugation.
* For a permutation \(p\) of the two indices, both operators intertwine the
  first projection with the projection at \(p(\mathrm{false})\) on their
  respective inductions.
* For each \(b\), the block from \(b\) to \(p(b)\) satisfies `Split.Regular`.
  This uses opposite-induction coefficients at the **target** support.
  Remove the Levi extensions from the two block maps and require a common
  deformation for the transported first map and the second map.

The conclusion is existence of componentwise comparison data. The criterion
uses additivity to transport the splitting, and equivariance of \(A\) and
invertibility of the transported tempered operator to control nonvanishing
on both pieces.
It leaves the deformation and projection identities as hypotheses.
