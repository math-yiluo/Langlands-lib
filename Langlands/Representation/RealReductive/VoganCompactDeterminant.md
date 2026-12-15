# Compact determinant correction of a Vogan character

Given Vogan character data $\gamma$, `hasThetaStableData` constructs the data required by
`VoganCharacterData.HasThetaStableData`. The parabolic comes from the compact grading,
the minimal pair and exponent from `splitChamber`, and the character on the zero Levi
from `inducingCharacter`. This construction implements the compact character condition in
`Vogan.ThetaStableData` using the adjoint representation.

Write $T$ for the compact Cartan factor and $V=\mathfrak u\cap\mathfrak p$ for the
noncompact part of the nilradical. The equality of $T$ with the image of the zero Levi
allows us to use invariance of $V$ under the compact Levi. Restricting the adjoint action
and taking its determinant defines `compactDeterminant` on $T$. Extend the coordinate
forms of a basis of $V$ to the ambient Lie algebra. Continuity of the ambient adjoint
matrix coefficients then gives continuity of this determinant.

For $X$ in the compact Cartan Lie algebra, project a nilradical root basis to $V$ along
the compact part. Each root and its transform by the Cartan involution agree on $X$,
so the projected vectors are eigenvectors for the bracket with $X$ whenever nonzero.
Extract a basis from this spanning family. In that basis the adjoint action of $\exp X$
is diagonal with entries obtained by exponentiating the bracket eigenvalues. Thus its
determinant is the exponential of the trace computed in `trace_noncompact`.

Dividing the restriction of the original character by this determinant leaves the
compact differential $\bar\lambda-\rho(\mathfrak u)$. Pull the quotient back along
`zeroLeviToCompact`. The root geometry, maximality of the split subspace, abelianness of
the zero-Levi Lie algebra, chamber inequalities, and vanishing of the shifted weight on
the required derived directions supply the other conditions.
