# Testing admissibility on modules of the compact pair

For a module of `R.compactPair`, `admissible_of_compact_tests` deduces
`IsAdmissibleGKModule` from finite dimensionality of the intertwiner spaces
from every finite-dimensional module of this pair in the universe of the
ambient algebra. These test modules need not be irreducible.

This criterion connects the compact pair used for the cochain calculation
with the continuous matrix representations in the definition of admissibility.
It follows from finite-dimensional linear algebra and the restriction of a
compact differential to invariant subspaces.

Fix a matrix representation on $D=\mathbb C^d$. From all intertwiners into
$V$ choose a finite family minimizing the dimension of their common kernel.
Adding any further intertwiner leaves that kernel unchanged by minimality.
Hence every intertwiner factors uniquely through the image $U$ of the family
in a finite product of copies of $V$.

The image is invariant by equivariance. The construction `compactSubmodule`
restricts the group and Lie algebra actions to such an image. Stability under
the differential and the compatibility of the restriction follow from
`IsKTypeDifferential.apply_mem` and `IsKTypeDifferential.restrict`.
Transport along coordinates in a finite basis places this module in the
test universe. Precomposing with the inverse coordinate map embeds the
intertwiner space from $U$ into the one from the transported module.
Finally a linear section of $D\to U$ realizes factorization as a linear
injection of the original intertwiner space into the one from $U$. The
argument works even without using continuity of the given matrix action.
