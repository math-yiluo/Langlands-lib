# Count of a regular elliptic stable class in `U(p, q)`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.UnitaryClassCount` proves
that a `ClozelRealPlace.UnitaryStableClass` at a regular elliptic point of `U(p, q)` has
`binom(n, p)` members: the points of `U(p, q)` conjugate in `GL_n(ℂ)` to a regular elliptic `γ`
form `binom(n, p)` conjugacy classes of `U(p, q)`.

## Results

- `card_signatureWeylSubgroup`: the permutations of `Fin n` preserving the block of the first `p`
  indices (`signatureWeylSubgroup`,
  `Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses`) number `p! (n - p)!`.
- `card_quotient_signatureWeylSubgroup`: the index of this subgroup in the symmetric group is
  `binom(n, p)`.
- `eq_of_torusPoint_eq`: at a regular angle tuple, Weyl permutations giving the same torus point
  are equal.
- `isConj_torusPoint_permute_iff`: at a regular angle tuple `θ`, the torus points of the permuted
  tuples `w θ` and `v θ` are conjugate in `U(p, q)` exactly when `w` and `v` lie in the same coset
  of the signature Weyl subgroup.
- `unitary_class_count hp σ hσ μU γ hr he c M : M.size = n.choose p`.

## Proof of `unitary_class_count`

The involution is the signature involution (`eq_productUnitaryInvolution`, module
`CentralizerMass`). The point `γ` is conjugate in `U(p, q)` to a torus point `torusPoint θ` with
regular angles (`exists_isConj_torusPoint`). Each representative of `M` is stably conjugate to it,
hence conjugate in `U(p, q)` to the torus point of a permuted tuple `w_i θ`
(`exists_isConj_permuteUnitaryAngles`). The map `i ↦ w_i` modulo the signature Weyl subgroup is
injective because the representatives are pairwise non-conjugate (`isConj_torusPoint_permute_iff`),
and surjective because every `torusPoint (v θ)` is stably conjugate to `γ` and so conjugate to a
representative (`M.exhaustive`). Hence `M.size` is the index `binom(n, p)`.

## Sources

Clozel–Labesse, *Changement de base pour les représentations cohomologiques de certains groupes
unitaires*, Appendice A (1999), printed p. 123: `d(I_p(ℝ)) = binom(n, p)` for the unitary group of
signature `(n - p, p)`. Here the number is obtained by counting cosets of the Weyl group of
`U(p) × U(q)` in that of `GL_n`, as in the item *The counts* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement`.
