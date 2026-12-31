# Enlarging a Springer truncation by Picard translations

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, proof of
Proposition 4.15.1 on p. 85, uses the affine part of the Picard group
after passing to projective lattice quotients. Here is a local calculation
for an approach by proper representatives. It uses the finite type
presentations of local functors as in §§3.2–3.4 and the reduction of the
Springer presentation. It takes the initial truncation modulo translations
as a hypothesis.

For any natural Picard action on such functors, `smul_stage` proves that
acting by one Picard stage on one Springer stage has image in a single
Springer stage. Indeed, write each term of a sequence in the image as a
translate. Apply `IndSchemePresentation.stageBound` first to the Picard
sequence, then to the Springer points along the first subsequence. Reindex
the first interpolating point over the product ring by the second
subsequence. The action on these two points interpolates the resulting
subsequence by naturality. The converse direction of the same criterion
gives the uniform bound.

`SpringerModel` identifies the point action on a disc with such an action
over the field of parameters. The Springer stages are projective.
`LocalBound` specifies a truncation meeting every orbit and a proper
parameter scheme for the translates of that truncation by a given set H.

Suppose a stage covers modulo Picard translation and H lies in one Picard
stage. `SpringerModel.localBound` uses the inverse of a translating element
to reach the truncation. Apply `smul_stage` and take the reduced projective
stage given by `IndSchemePresentation.projectiveReduction`. Every field point
of the enlarged stage lifts to its reduction since a surjective closed
immersion pulled back to a field is an isomorphism. The resulting proper
family is equipped with a closed immersion into the scheme reduction, with
the stated compatibility on field points. This argument assumes the scheme
reduction and the two stage hypotheses. It does not require a choice of
lattice quotient or any properness assertion for the whole local fibre.
