# Non-good orbital terms in a quotient of the adelic cover

`kpAdelic_image_orbitalIntegral_eq_zero_of_not_good` applies to a surjective
homomorphism from the restricted product cover to a locally compact
Hausdorff group, in particular the projection to the split-center quotient
with these properties. Suppose the coefficients are finite and the test
function transforms under their image by the inverse of a faithful
character. If a lift fails goodness for the original adelic projection,
the orbital integral of its image vanishes. The theorem uses a regular
Haar measure on the centralizer which is also right invariant, and a
compatible quotient measure.

This adapts the proof in `KPDensityNonGoodOrbits` to an image group that
need not be presented by a cocycle. Failure of goodness gives an element
conjugating the lift to its product by a nonidentity coefficient. This
identity passes to the image, where the coefficient is still central by
surjectivity. Injectivity on coefficients is unnecessary. The finite
character gives a nontrivial unitary factor for translation of the test
function.

More generally, `kpTraceOrbitTranslate` takes a conjugator that changes a
group element by a central factor. The conjugator normalizes the
centralizer, so left multiplication defines a homeomorphism of its left
quotient. The pushforward of a regular nonzero right-invariant measure is
again regular, nonzero and right invariant, hence a positive real multiple
of the original measure by `exists_pos_smul_eq_of_rightInvariant_quotient`.
The orbit function changes by the given unitary factor. A nonzero integral
would identify the positive real multiple with this factor, forcing it to
be one. This proves `orbitalIntegral_eq_zero_of_central_conjugate`.
