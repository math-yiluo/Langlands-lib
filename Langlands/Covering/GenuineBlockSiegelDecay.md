# Cut-average decay in block Siegel chambers

Conjugating a pure archimedean cut through the factors on its right gives a
real one-parameter subgroup. Its finite projection is the identity and its
mixed matrix is the identity plus a real multiple of the conjugated cut
direction. A cut at two adjacent coordinates in one block contains the
elementary unipotent joining those coordinates, so its adelic projection
meets the complement of the parabolic radical.

The private adjacent-pair estimate uses the vanishing cut average to
express the constant term as an average of iterated translation
differences. The compact cut representatives can be chosen with finite
parts close enough to the identity that the finite level absorbs them
uniformly over the compact outer factors. Transport across the left
upper triangular factor and invariance under the lifted cuts in the
radical reduce the archimedean cut to entries within the selected
block. Moving this cut through the positive diagonal \(d\) on its right
sends its direction \(Z\) to \(d^{-1}Zd\). Its norm is bounded by a fixed
constant times \(e^{-\delta}\), where \(\delta\) is the selected adjacent
gap. The archimedean line estimate
raises the contraction to the order of the difference while the height
contributes a fixed power from uniform moderate growth. The order can
therefore be chosen for any prescribed rate.

`exists_norm_blockConstantTerm_le_on_blockSiegel` assumes positive rank
over a number field with compact additive adelic quotient. The cover
projection is proper, open and surjective, with central kernel killed by a
fixed positive integer. The input is continuous, left invariant under the
lifted rational Borel, of finite level, archimedean smooth and of uniform
moderate growth. Its block constant term is left invariant under lifted
cut elements projecting into the parabolic radical and has zero average
along each nontrivial maximal cut with a lift projecting outside that
radical. The bound is uniform over compact outer factors, with the left
factor upper triangular, for logarithmic diagonals in the block Siegel
chamber with uniformly bounded sums within each block.

The proof sums the bounds for all adjacent pairs. A positive maximum gap is attained by
one of them. When the gap is zero, bounded block sums put the full
logarithmic diagonal in a compact ball. Properness of the cover and
continuity of the fold give the bound there. The estimate
`norm_le_of_blockSiegelChamber` converts the gap bound to decay at any
exponential rate in the norm of the logarithmic diagonal.
