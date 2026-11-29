# Common constituents and actual cuspidal association

This module proves the common-constituent to association direction of the
Theorem of Renard VI.5.4 under explicit premises. It does not prove the
complete theorem.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.5.4, printed p.174 / PDF p.180,
registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
This derived internal statement retains exactly the association and common
irreducible subquotient clauses of the existing represented theorem, with
its arbitrary actual parabolics, independent field and carrier universes,
and written-out all-proper-parabolic supercuspidality conditions.

`leviCommonConstituentAssociation_of_geometricLemma` uses the exact
represented VI.5.1 and VI.5.2 statements at carrier universe `v`, and the
published exact represented VI.2.1 cuspidal embedding statement
`LeviCuspidalEmbeddingStatement` at carrier universe `max u v`. All three are explicit premises. Exactness of the
actual normalized Jacquet functor is supplied by the published proof
`leviParabolicFunctorsExact`, with no new exactness premise.

Apply the cuspidal embedding assertion to the common irreducible
constituent. Its conclusion supplies an irreducible supercuspidal actual
quotient of the Jacquet module at one actual parabolic `Q = LU`.
The proof uses this quotient directly. It maps both original subquotient
occurrences by the same Jacquet functor, using the published
`ExactSmoothTransport.map_isSubquotient` and the exactness proof. Actual
subquotient transitivity puts the chosen supercuspidal quotient inside
both `r_Q i_P rho` and `r_Q i_P' rho'`.

The constituent extraction in `LeviJacquetCuspidalConstituentReduction`
identifies both inducing data with the same datum on `L`. Compose the
first group-scheme isomorphism with the inverse of the second. The
published `comp_innerIso_hom_of_common_target` gives its exact ambient
conjugation equation with representative `g'⁻¹ * g`. Compose the first
linear equivalence with the inverse of the second; injectivity of the
second and the isomorphism identities on rational points prove its
required original-action equivariance.

No finite length, admissibility, standardness or Jacquet admissibility is
assumed in this deduction. The embedding conclusion's separate nonzero
Jacquet, supercuspidal whole-Jacquet and ambient embedding components are
not needed here; its supplied supercuspidal Jacquet quotient suffices.
