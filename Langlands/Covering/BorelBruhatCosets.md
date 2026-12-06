# Bruhat representatives of the rational Borel cosets

Over a field `K`, `borelBruhatCosets` indexes the cosets of the standard Borel
of `GL_r(K)` by a permutation `w` and an element of
`permutationUnipotentMinus r K w⁻¹`. The representative of such a pair is
`P_w⁻¹ v`, where `v` lies in `N ∩ P_w N⁻ P_w⁻¹`. The same matrix `P_w` is
used by `borelIntertwiningIntegrand` and by the matrix Bruhat cells.

Every invertible matrix lies in an upper triangular double coset. The
coordinate map `upperBruhatCellMap` then writes it as `b P_w⁻¹ v`.
Equality in the Borel coset quotient says that the representatives differ by
left multiplication by an upper triangular matrix. This leaves their Bruhat
cell unchanged. Disjointness of the cells identifies the permutations, and
injectivity of the coordinate map within the cell identifies the two `v`.

The equivalence is the rational Bruhat reindexing at the start of the proof
of Kazhdan–Patterson, *Metaplectic forms*, Proposition II.1.2, printed p. 110,
PDF p. 77. Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
