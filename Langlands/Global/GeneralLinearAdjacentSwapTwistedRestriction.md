# Twisted restriction to an adjacent pair of blocks

The function `adjacentSwapTwistedRestriction` restricts an ambient adelic
function \(\phi\) along the merged-block embedding \(\iota\) after a fixed
right translation by \(k\). It multiplies the restricted function by a
determinant norm power, giving \(x \mapsto |\det x|_{\mathbb A}^{s}\phi(\iota(x)k)\).
The exponent \(s\) is arbitrary. The source group has rank \(r+t+2\), where
the adjacent blocks have sizes \(r+1\) and \(t+1\).

For \(k\) in the ambient standard maximal compact, rank transport of
`twistedBlockRestriction` preserves archimedean smoothness, right invariance
under some finite adelic open subgroup, and right \(K\)-finiteness under the
corresponding ambient hypotheses.

The images of the source unipotent radical lie in the ambient unipotent
radical by `GeneralLinearAdjacentSwapRestrictionGeometry`. The block
triangular determinant formula gives determinant one on the source
radical. The character factor and the ambient function therefore both
respect left translation by the source radical.

At a finite place \(v\), the merged-block embedding maps a matrix supported
at \(v\) to another matrix supported there by naturality under the place
projections. It preserves integrality because its entries, and the entries
of its inverse, consist of the source entries and identity matrix entries.
Conjugating the embedded matrix by \(k^{-1}\) still gives a matrix in the
local integral subgroup at \(v\). The determinant norm is one on the
standard maximal compact since it is a continuous homomorphism to the
positive real units. These facts give right invariance of the twisted
restriction under the source integral subgroup at each place where the
ambient function is right invariant under the ambient integral subgroup.
