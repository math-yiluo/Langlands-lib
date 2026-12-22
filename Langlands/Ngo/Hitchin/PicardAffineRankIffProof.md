# Independence of affine rank from the Picard representation

`picardAffineRankIff` proves `PicardAffineRankIffStatement`, the
model-independent form of the dimension comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.9.3. The forward implication
uses `PicardKernelComparison.hasPicardAffineRank` with the unframed
representation $P$ in the comparison. For the converse, the witness
of `HasPicardAffineRank` can use a different representation $P'$.

## Comparing two unframed representations

`UnframedPicardRepresentation.groupIso_nonempty` applies `extend_hom`
in both directions to the identity of $J$. This uses smoothness and
affineness of $J$ over $X$. Every family of $J$-torsors admits the
identity map along this extension, so each induced group homomorphism
sends the class of a torsor to the class of the same torsor. To test a
composite against the identity, `local_ext` reduces the equality to
points given by families of torsors after fppf localization. The two
class formulas then give both inverse identities.

## Transporting the quotient

`UnframedPicardRepresentation.transfer_ranks` composes the inclusion
of the identity component of $P'$ with this isomorphism to $P$.
The composite is an open immersion. The test for factoring through
it follows from `InRelativeIdentityComponent.comp` applied first to
the isomorphism and then, for the converse, to its inverse. The same
map from the component onto the abelian variety therefore witnesses
both Chevalley ranks for $P$. Its kernel and relative dimension are
unchanged. Applying `PicardKernelComparison.hasGlobalDefect` to these
ranks gives the asserted dimension of the stack kernel.
