# The intertwining integral under refinement

The lifted block permutation has the same Weyl representative and the same
inverted matrix positions as the coarse permutation. In
`refinementIntegral_tests` one relabels those positions and applies the fine
integral at a point translated by the permuted compact Levi. Conjugation of
the inversion radical preserves the product Haar measure. Moving the Levi
translation to the left of the source section then acts on its value by the
untwisted block representation. The same Levi acts on the target section
through the reindexed block representation, and reindexing commutes with the
coefficient evaluation for induction in stages.

The scalar identities hold against the fine smooth dual tests composed with
coefficient evaluation and all its compact translates.
`isIntertwiningIntegral_of_refinement` recovers the full coarse weak
integral from those tests. For each coarse smooth functional it chooses a
compact open subgroup of the Levi fixing the functional. The subgroup lies
in the maximal compact Levi, and after conjugation by the Weyl representative
and the evaluation point it fixes both sections by right translation. The
coordinate changes are measure preserving, the integrand is equivariant, and
the proposed integral belongs to the subgroup's fixed space. Admissibility
makes that space finite-dimensional. Compact averaging and separation by the
fine tests now give scalar integrability and the required integral identity
for the coarse functional.

The comparison supplies the integral step for the block refinement in
Mœglin–Waldspurger's Proposition I.10. It uses the Library's realization of
both integrals in inversion coordinates with product Haar measure.
[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.10, p. 639](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/).
