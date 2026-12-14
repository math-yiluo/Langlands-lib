# Pullback of rational level tests and characters

Given a group isomorphism carrying one subgroup onto another, `levelPullback` is the ring equivalence of rational Hecke algebras obtained by pulling functions back. No topology is needed to define it. For compact open levels it intertwines `heckeInversion`.

For an open compact subgroup on the source with a Haar measure, `chartCharacter` evaluates a complex corner character on the rational tests in the target chart. This determines the corner character uniquely. If the character respects star and the target level is also compact open, inversion of a target test gives complex conjugation of the value. For a smooth representation on whose fixed vectors the corner acts by the given character, the integrated action of a pulled back test is the value of `chartCharacter` times the integrated action of the source level indicator.

## Origin and proof

The construction is the change of variables in `heckeMul_apply` induced by the group isomorphism. It transports cosets bijectively and intertwines the group actions on them. Choices of representatives differing by a right level factor give the same summand by left invariance after inversion. Inverse pullback gives the inverse map, and `heckeInversion_apply` proves the inversion identity on representatives. The character assertions then follow by surjectivity of the pullback and the injectivity, inversion and integrated action lemmas for `rationalCharacter`.
