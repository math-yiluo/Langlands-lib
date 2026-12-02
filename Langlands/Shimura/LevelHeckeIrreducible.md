# Simple modules of algebraic level Hecke operators

`FixedIrreducibleLevelHeckeStatement` gives two properties of nonzero compact
open fixed vectors in a smooth irreducible representation over a field of
characteristic zero. The fixed vectors are simple as a module over the level
Hecke algebra. An isomorphism of the fixed-vector Hecke modules of two such
representations implies that the representations are equivalent.

These are the fixed-level implications of David Renard, *Représentations des
groupes réductifs p-adiques*, French version dated 9 July 2026, III.1.5,
Theorem (i) and (ii), printed pp. 60–61. The algebraic Hecke operators in this
module are finite coset sums. The characteristic-zero assumption allows division
by the length of a double coset.

`inv_card_smul_doubleCoset_apply` compares the unnormalized double-coset
operator with translation followed by compact averaging. Averaging fixes the
sum of coset terms and identifies the average of each term with the average
of the translate. Scaling by the inverse coset count gives the comparison.
Linearity extends the comparison from elements of the group to their group
algebra.

`isSimpleModule_fixedVectors` starts from a nonzero fixed vector. In an
irreducible representation it generates the whole group-algebra module.
Averaging a group-algebra translate gives a Hecke translate, so the fixed
vector generates the whole fixed-vector module over the level Hecke algebra.

`equiv_of_fixedVectors_equiv` takes a nonzero fixed vector and its image under
the given Hecke-module equivalence. If a group-algebra element kills the first
vector and has a nonzero value on the second, a further group-algebra element
sends that value to the second vector. Averaging this composite gives a
normalized Hecke operator that kills the first vector and fixes the second.
Hecke equivariance rules out this possibility. Applying the same argument to
the inverse equivalence gives equality of the kernels of the two cyclic maps.
The induced equivalence of their group-algebra quotients gives the
representation equivalence.
