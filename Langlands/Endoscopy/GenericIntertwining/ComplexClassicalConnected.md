# Connectedness and the split center in types B and C over ℂ

The two results `bc_connectedSpace` and `bc_zeroGroup` supply group hypotheses for applying the real reductive character formula. The proofs use the matrix models of `SplitBC`, with the Lie algebra and Borel pair of `ComplexClassicalPrincipalSeries`.

## Connectedness

Use the real diagonal matrix $D$ whose entries are the strictly increasing Borel labels. On the compact subgroup of the identity component, maximize the involution trace pairing of a conjugate of $X$ with $D$, for $X$ in the self-adjoint space. The first and second variation result of `PositiveCartanChamber` gives a conjugate $T$ commuting with $D$. On a common eigenvector for the adjoint actions of $T$ and $D$, a positive eigenvalue for $D$ implies a nonnegative one for $T$. The identification of Lie algebras in `IdentityComponentCompactCartanFormula` transports these conditions to the original group.

Take $X$ to be the conjugate of $D$ by an arbitrary maximal compact element $k$. Then $T$ is diagonal because the entries of $D$ are distinct. A nonzero term of the determinant of the conjugating matrix gives a permutation of the entries of $D$ producing the entries of $T$. These entries are odd under reversal by the form equation. For every pair of adjacent indices the corresponding paired matrix unit is a common eigenvector with eigenvalues the differences of the entries. It is nonzero even at the middle pair for the alternating form, and adjacent indices cannot be mirror images in odd dimension. The eigenvalue inequality now shows that the permutation is monotone, hence the identity.

Thus an element of the identity component times $k$ centralizes $D$ and lies in the diagonal torus. This torus is parametrized continuously by a product of copies of $\mathbb C^\times$, so $k$ lies in the identity component. Cartan decomposition gives the result for the entire group since every exponential belongs to the identity component.

## The norm-one subgroup

An element of the central split Lie algebra commutes with $D$, hence is diagonal. Its commutation with each adjacent paired matrix unit forces equality of the adjacent entries. All entries are therefore equal, and oddness under reversal forces them to vanish. The result of `CompactCartanSplitCenter` for a zero central split Lie algebra puts the identity component in the norm-one subgroup. Connectedness finishes the proof. Both arguments include the empty symplectic index set and the one-dimensional orthogonal case.
