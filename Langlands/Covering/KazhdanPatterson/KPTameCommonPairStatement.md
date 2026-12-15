# Shared tame models and rank-two pairs

`KPTameCommonPairStatement` concerns two genuine discrete subspaces on the same quotient for a twist-zero rank-two cover. Both contain a nonzero vector fixed by the normalized integral splitting at the given tame place. For each, take any Hermitian pair for which the standard Hecke scalars are the residue cardinality's square root times the trace, and the determinant, respectively. Use the same Haar measure and the uniformizer of the local field data in both parameters.

Equality of trace and determinant is equivalent to existence of one irreducible admissible local representation for which both subspaces are isotypic, with a split topology compatible with the specified local cover equivalence. There is no assumption of a common central character beyond genuineness.

This is an internal link between `KPTraceCoverData.RankTwoTameScalars` and the local condition of `KPRankTwoDiscreteMomentStatement`. It is motivated by the isotypy criterion `KPTraceCoverData.tameParameter_eq_iff`. It does not assert existence of the two pairs.
