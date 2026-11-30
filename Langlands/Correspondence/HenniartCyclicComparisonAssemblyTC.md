# The comparison submodule on a monomial generator

`Langlands.Henniart.Numerical.exists_candidatePairCompatibleSubmodule_inducedTC`
starts with a relatively regular conjugate-inverse Hecke character with a weak cuspidal
induction gives an irreducible unitary induced reciprocity representation.
Constituentwise cyclic transfer supplies its upper Weil and automorphic
associations. At the nonsplit completion square the witnessed-generator
comparison identifies the restricted exact class and the base-changed support
with the corresponding sums of upper witnesses. The generated isometries map
each witnessed Weil element to its associated automorphic element, so the
transported lower element belongs to the comparison submodule with the
sum of the upper witnesses as its witness.
[Witnessed comparison](../Global/Arithmetic/HenniartWitnessedCyclicComparisonTC.md)

The exact local induction formula identifies the lower Weil element. The
comparison submodule is stable under modulus-one unramified twisting by
equivariance of base change and the twist properties of the two composites.
The local degree is preserved by the completion isomorphism, so transport
also preserves the unramified character with the chosen parameter. This
yields the corrected exact class used in the Brauer span of Henniart (2000),
§§3.4 and 3.7. [Linear comparison](HenniartCandidatePairLinearComparison.md)

`exists_weilImage_realizeExact_monomialTC` gives the corrected class in the
Weil image of a single totally complex base. It uses the witnessed local
restriction of the induced reciprocity representation and twists the
witnessed generator by local transfer reciprocity.
