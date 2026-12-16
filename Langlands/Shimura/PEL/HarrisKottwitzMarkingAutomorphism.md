# Similitudes of a marked rational object

`VirtualDatum.FormSimilarity` records that a given rational isomorphism
intertwines the algebra and Frobenius and pulls one specified form back to
a nonzero rational multiple of another. Composition and inversion preserve
this property by functoriality of rational pullback. Conjugation by such an
isomorphism thus identifies the two groups of self-similarities.

Let the ambient algebra be a division algebra and let the rational entry
$\gamma$ be regular. For a virtual reference with this entry, put
$S=K[\gamma]$. The regular commutant computation `regular_centralizer_mem`
identifies the centralizer algebra with this field inside the ambient
algebra. `VirtualReference.centralizerUnit` reads the underlying unit of a
rational centralizer point in $S$. The similitude equation means that
$\bar u u$ equals the rational multiplier. Conversely a unit with this
property gives a rational centralizer point.

`formSimilarity_iff_centralizer` applies this description to the form with
coefficient $b\in S^\times$. The reference commutant gives a unit $u$ for
any equivariant automorphism. By `form_pullback` the new coefficient is
$b\bar u u$. Faithfulness and injectivity of the change of form turn
similarity into $b\bar u u=qb$. Cancelling $b$ gives the norm condition
above. Conversely the same pullback computation proves similarity for the
image of each rational centralizer point.

`centralizerAut` transports this action along an identification of another
virtual object with the reference. When the identification respects the
lines of its polarization and the changed reference form,
`formSimilarity_iff_centralizerAut` identifies all equivariant rational
automorphisms preserving the polarization line with the image of this
action. These results are derived from the rational commutant and form
identities in `HarrisKottwitzChangeSimilarity`.
