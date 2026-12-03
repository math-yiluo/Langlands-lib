# Comparing the Weil groups of a completion tower

The auxiliary-place calculation compares an inducing field in a common
algebraic closure with a standalone completion. The Weil maps use chosen
algebraic closure isomorphisms. The direct and composite choices in a tower
differ by an absolute Galois element over the base field.

`exists_extensionWeilEquiv_comp_eq_conjugation` constructs this element from
the two closure isomorphisms. Checking the Galois projections suffices because
the Weil projection is injective. When the bottom extension is a field
isomorphism, the comparison gives a Weil group isomorphism compatible with the
two embeddings of the inducing Weil group. The three field universes are
independent. `character_galoisConjugationWeil` proves that this correction
preserves continuous characters. For a fixed Weil element, the invariance
condition on the conjugating element is closed in the absolute Galois group and
holds on the dense image of the Weil group by multiplicativity.

`continuousInduce_characterClass_eq_extensionWeilMap` compares induction from a
prescribed intermediate field with induction along the Weil map of an
isomorphic standalone field, when the characters correspond on field units.
The set of Galois elements identifying the two embeddings is a coset of an open
fixing subgroup, so there is a Weil element in that coset. The conjugation
square of the normalized reciprocity family identifies the characters along
the resulting subgroup comparison. The exact induction equality then follows
from invariance of induction under conjugation.

The module uses the actual closure and Weil maps in `ExtensionWeilEquiv` and
`ExtensionWeilRangeConjugation`, the tower comparison of `FiniteGaloisTower`,
and the reciprocity square in `BrauerKernel.ConjugateTransport`.
