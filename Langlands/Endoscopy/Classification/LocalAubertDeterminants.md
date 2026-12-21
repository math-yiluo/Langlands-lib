# Determinants and restriction to the residual Levi

The support rank used in the Aubert sign changes by one for each general
linear block that is removed. `LeviRestriction.ofBlocks` supplies the
geometric input to this calculation in `LocalAubertRank`, given an
isomorphism of group schemes over a field
\[
  M \simeq L_B \times N
\]
where \(L_B\) is the general linear Levi of block shape \(B\).
The inclusion of \(N\) has a retraction, and the kernel of restriction
on rational characters after tensoring with \(\mathbf Q\) has a basis
indexed by `Fin B.length`. By `ofBlocks_basis`, the vector for a block
is its determinant character pulled back to \(M\) and tensored with \(1\).

For any left factor \(L\), `point_decomposition` checks the product
formula for a generalized point of \(M\) by applying both projections.
Evaluating a character on this formula proves that the sum of its two
restricted characters pulled back to \(M\) recovers the original
character. Tensor induction extends the identity to rational coefficients.
For a character vanishing on \(N\), the second summand is zero.
Consequently pullback along \(M \to L\) and restriction to \(L\)
give inverse maps between the rationalized characters of \(L\) and
the kernel of restriction to \(N\). `kernelEquiv` records this equivalence.
Applying it to `blockDeterminantBasis` after extension of scalars gives
the stated basis.

This is an internal calculation for the support comparison in the
co-tempered character identities of AGIKMS, §5.4, using the sign
conventions of §4.4 and Appendix B. The product identification for
a specific supporting Levi is a hypothesis.
