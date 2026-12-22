# Standard measures after restriction to a Levi

The ordinary terms in Halleck-Dubé, Lemma 16.14, formula (16.2.2)
(p. 154), use the local integrals in smaller Levi subgroups. This module
derives a normalization fact needed to compare those integrals with
weighted local families in the setting of Definition 16.5 and Theorem 16.6
(p. 152).

For a comparison of a cell row with an ambient orbit, `stabilizerIso`
restricts the closed embedding of rational points to the stabilizers.
The image equality in the comparison makes this an isomorphism of
topological groups. `map_stabilizer` identifies the pushforward of the
face stabilizer measure with the ambient stabilizer measure when the
ambient orbit measures share their quotient. Indeed, the two masses of
the stabilizer intersected with the ambient integral subgroup each give
one when multiplied by the same quotient mass. Haar uniqueness in
`map_haar_of_unit_mul` then gives equality.

The inverse isomorphism carries a largest compact subgroup to a largest
compact subgroup and preserves its mass. `faceMeasures_standard` applies
this argument class by class after identifying the ambient representative
with the image of the face representative. It requires standard
normalization on the original family. No independent normalization is
imposed on the stabilizers of paired families.
