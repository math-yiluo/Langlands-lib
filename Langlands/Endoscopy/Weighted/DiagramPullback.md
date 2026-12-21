# Pullback at the semisimple point

For the symmetric roots with nontrivial dual norm, take the product of
the two sequences of `OrbitSequences`. Here `Induced` consists of units
at embeddings, `Unordered` consists of units on opposite pairs, and
`Signed` consists of reciprocal units on each pair. The two sequences use
the same positive embeddings. This is an auxiliary construction for the
root factors of Mœglin–Waldspurger I.2.2 and the normalization of I.6.3(13).

`HasValues` specifies the point of the signed product by prescribing the
semisimple root value in every embedding. Under sign reversal of the two
denominators and the cycle condition on the dual parameter, `Signs.proj`
identifies this point with the image of `diagonalLift`. Indeed,
`lift_quotient` gives the identity in the root field, and each embedding
preserves division. The sign conditions hold for `NormCharacters.adapted`
when the original denominators change sign.

For any compatible root and coroot maps as in `TorusSequence.Coordinates`,
the root image of the point part of a cycle is invariant, since the root
map kills the differential. Thus `fixed_coordinate` applies to any such
cycle with this projected value. The coordinate associated to the lift
also determines a term under the defect of the norm section. By
injectivity of the kernel inclusions, both this defect and the coordinate
can be calculated componentwise. At a positive embedding, `defect_at`
therefore gives the inverse lifted value when the inverse Galois action
changes its sign, and one otherwise.
