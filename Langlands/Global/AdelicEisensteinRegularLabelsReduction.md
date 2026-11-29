# Affine exponent labels in every standard target family

`EisensteinRegularLabelsReductionStatement` derives
`EisensteinConstantTermExponentLabelsStatement` from automorphic
exponent decomposition and the sign criterion for square-integrable
inducing forms. It gives one bound on the number of affine labels and
one polynomial degree bound over every standard family.

`eisensteinRegularLabelsReduction` takes the uniform bounds from
`eisensteinRegularLabelsOneFamily`. For a target in another family,
`standardTargetConjugacy` chooses a target in the first family,
an isomorphism of parabolics and a compatible split map. The new
slopes and offsets are the pullbacks of the original ones.
Dominant positive points are preserved by the comparison. Evaluating
the pulled-back parameter and half modulus is the same as evaluating
them at the image point, so the unitary bound follows.

In the common regular region the series is continuous and left
rationally invariant. The normalized radical averages at the two
targets agree by rational conjugation after translating the argument.
Translating each polynomial orbit along with the average carries its
parameter by pullback and preserves its degree. The same finite list
can therefore be used at the new target.

This proves the independence of the standard target family for the
regular labels of Lapid, *On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, Proposition 4, (13) and Lemma 6,
printed pp. 321–322. The conjugacy uses the relative-root description
and rational conjugacy of minimal parabolics in Borel–Tits,
*Groupes réductifs* (1965), Théorème 4.13(b) and §§4.15–4.16.
