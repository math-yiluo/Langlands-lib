# Isotypic decomposition of the canonical cuspidal space

`groupSchemeCanonicalCuspidalIsotypicDecomposition` proves
`GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement`. The hypothesis
supplies compactness of every integrated compactly supported continuous weight
on the positive-torus cuspidal Hilbert space.

## The implemented proof

1. *The canonical action is unitary and continuous.* The bounded canonical
   action `canonicalFullAEL2CuspidalBoundedRightAction` is by definition the
   norm-preserving restriction-quotient action on the cuspidal subspace
   (`norm_quotientFullAEL2CuspidalBoundedRightAction`). Polarization
   (`LinearMap.norm_map_iff_inner_map_map`) turns norm preservation into
   preservation of the inner product, and the restriction-quotient orbit map
   `quotientFullAEL2CuspidalOrbitMap` gives continuity of each orbit.
2. *Compactness transported to the canonical space.* For each compactly
   supported continuous weight `f`, the integrated operator
   `integratedIsometricAction` of the canonical action and
   `quotientFullAEL2CuspidalIntegratedAction` are the Bochner integral of the
   same weighted orbit (`quotientFullAEL2CuspidalIntegratedAction_apply`).
   The isometric isomorphism `fullAEL2CuspidalEquiv`, from the positive-torus
   cuspidal subspace onto the canonical cuspidal subspace, intertwines the
   positive-torus integrated operator `fullAEL2CuspidalIntegratedAction` with
   this canonical operator (`fullAEL2CuspidalEquiv_integratedAction`). The
   Haar measure on the full adelic group is the same on both sides. So the
   canonical operator is the conjugate of a compact operator by an isometric
   isomorphism, and is compact.
3. *Discrete decomposition.* `invariantSubspaceDiscreteDecomposition`,
   applied to the whole canonical cuspidal space as the closed invariant
   subspace, gives a set `A` of pairwise orthogonal, nonzero, closed,
   invariant, topologically irreducible subspaces whose span is dense, each
   unitarily equivalent to only finitely many members of `A`.
4. *Hilbert sum.* Pairwise orthogonality gives an orthogonal family of the
   inclusion isometries, and density of the span gives the internal Hilbert
   sum (`IsHilbertSum.mkInternal`).
5. *Isotypic regrouping.* `unitaryIsotypicHilbertSum` regroups this sum by
   unitary equivalence classes. It gives the Hilbert sum of the isotypic
   components, each a finite sum of summands, the finite projection formula,
   invariance of each component and its intrinsic description as the
   supremum of all irreducible closed invariant subspaces unitarily
   equivalent to a representative.

## Correspondence with the source

Getz–Hahn, *An Introduction to Automorphic Representations* (2024):

- Corollary 9.1.3 and (9.5), printed p. 241 (PDF p. 253), state that the
  cuspidal space is a Hilbert direct sum of irreducible representations,
  each with finite multiplicity, written as the sum of its isotypic
  subspaces.
- Section 9.3, printed pp. 246–247 (PDF pp. 258–259), deduces this from
  compactness: Lemma 9.3.1 and Corollary 9.3.2 on printed p. 247 (PDF
  p. 259). Steps 2 and 3 above carry out this deduction on the canonical
  cuspidal space.
- The proof of (9.40), printed p. 266 (PDF p. 278), uses that each
  isotypic subspace is a finite direct sum of mutually isomorphic
  irreducibles. Step 5 supplies this grouping.

The source works on `A_G\G(A_F)` with smooth test functions and derives
compactness from Theorem 9.1.2. Here compactness of the integrated
operators for compactly supported continuous weights on the positive-torus
model is the hypothesis of the statement; the proof transports it to the
canonical quotient and does not prove it.

Literature ID `getz-hahn-2024-automorphic-representations`.
Retained PDF SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
