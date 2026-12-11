# Compact Cartan weight spaces and root operators

`compactCartanKWeightSpace` is the simultaneous eigenspace of the compact Cartan in a representation of the complexified compact Lie algebra. The complex Cartan is spanned by the image of the real Cartan, so the two eigenvector conditions agree. The Cartan bracket with a root operator gives a weight shift by the root at each application.

The normalized coroot gives `compactCartanCorootEvaluation` on imaginary-valued weights. For a compact root and an inner-type group, the elliptic Cartan `sl₂` triple restricts to the compact Lie algebra because both root spaces are compact. The adjoint action of an operator in a nonzero root space is nilpotent by Mathlib's weight-space criterion for the abelian complex Cartan.

The bracket of a positive compact root operator with the lowering operator of a different simple compact root is zero or lies in a positive compact root space. If the root difference were negative, the simple root would be the sum of two positive compact roots.
