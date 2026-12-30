# Shifted coboundaries of paired transporters

`pairedCoboundary` applies `pairedNormalizer` to the translations used in
`OriginFibre.translated_stable`. This is an intermediate step in the comparison
of rational moves for Waldspurger E, Lemma 5.1.

Write \(G\) for the image of the first transporter, and use \(H,J\) also
for the images in the group of the torus shifts at \(v,w_0\). For
\(a=GJ^{-1}H\), the shifted coboundary factors as
\[
 H(a^{-1}\sigma(a))H^{-1}
 = J (G^{-1}\sigma(G)) \bigl(\sigma(J^{-1}H)H^{-1}\bigr).
\]
The same identity holds over the second field. Both torus factors match
their partners on every character. Indeed, the chosen power of degree \(s\)
has graded reduction one at \(s\), since division by that power gives one.
Thus the power shifts match. Matching is preserved by products and inverses.
For the Galois action, `Chart.Realizes.torus` gives the same bijection on
weights in both fields, and `MatchedUnit.galois` compares the resulting
character values. The factorization therefore allows `pairedNormalizer`
to transfer the integral section with unchanged reduction.

An automorphism fixing the tame field realizes the same tame operator as
the identity and fixes each power value. Evaluating all characters shows
that the two actions agree on a power shift. This proves
`Chart.PowerShift.wild_fixed`. Together with the fixedness of the second
transporter and equivariance of the subgroup inclusion, it gives the
fixedness of the entire second translation.
