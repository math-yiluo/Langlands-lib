# Degrees from integral away Weil pairings

`Tate.awayLevelQuotientEquiv` identifies reduction of the integral away Tate
group modulo a positive level prime to \(p\) with the actual geometric
torsion at that level. Its kernel calculation uses division of coherent Tate
families.

`Tate.finrank_eq_card_levelKernel` computes the native rank of an actual
isogeny at a geometric identity point when an actual reverse map composes
in both orders to an invertible positive multiplication. The two
composition identities make the isogeny finite étale and put its kernel
inside that torsion level, so the geometric lifts of the identity have the
same cardinality as the kernel of the torsion map.

`DualWitness.awayLevelMap_eq_zero_iff_weil` detects vanishing of the image
of a torsion coordinate by divisibility of the Weil pairings with all
integral Tate vectors. The converse uses surjectivity of evaluation and
right nondegeneracy of the finite Weil pairing. Transporting this criterion
to an integral model of the pairing identifies the torsion kernel with
`Tate.RightRadicalMod`. `DualWitness.finrank_eq_card_rightRadicalMod`
gives the resulting rank identity.

The calculation gives the degree comparison needed for the passage
from isogeny classes to actual polarized abelian schemes in Lan,
*Arithmetic Compactifications of PEL-Type Shimura Varieties* (2008),
Proposition 1.4.3.3.
