# Conjugation of parabolic induction data

`ParabolicConjugationStatement` assumes that conjugation by a group element carries
one parabolic subgroup to the other and that the adjoint action carries their
split components onto one another. It identifies the nilradical subgroups under
the same conjugation and identifies the two half-sums of positive roots at
corresponding split vectors.

The result uses the root space and nilradical constructions in Wallach,
*Real Reductive Groups I*, §§2.2.6–2.2.7, printed pp. 50–51. The implication is
derived using the Library's description of `parabolicSubgroup` as the normalizer
of `parabolicSubalgebra`.

The proof transports each restricted root space by the adjoint action and
transports its weight by precomposition with the inverse split equivalence.
For a nonzero vector in a positive root space, its entire one-parameter
subgroup belongs to the parabolic. Conjugating this subgroup and differentiating
its action on the image of the original regular vector gives a nonzero scalar
multiple of the transported root vector in the target parabolic subalgebra.
Independence of the restricted root spaces forces the transported root to be
positive. Inverse conjugation gives the reverse correspondence. It follows
that the adjoint action identifies the nilradicals and the exponential
generators of their subgroups. The root space equivalences preserve the
multiplicities in the two finite sums defining the half-sums.
