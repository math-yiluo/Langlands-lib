# A paired diagonal on one block

`realDiagonalPairedVector` applies the complex paired change of basis on block $i$, extended by the identity on every other block, to a standard translation tensor basis vector. The ambient frame $u$ supplies the final coordinates. The involution $\sigma$ on the block is independent of the ambient frame.

`realDiagonalCountAction` proves `RealDiagonalCountActionStatement`. The embedded Lie element corresponding in paired coordinates to $\operatorname{diag}(z)$ acts on this vector by

\[
\sum_j w_{B.index(i,j)} z_j,
\]

where $w$ is `translationIndexWeight` of the original basis index. This gives the infinitesimal interpretation of the restricted weights in `RealDiagonalCountWeights`.

The proof first computes the flow in `realDiagonalCountFlow`. Complexification of an embedded single-block group element agrees with embedding its complexification. The paired exponential formula of `RealSegmentTranslationDiagonal` therefore moves the real flow past the change of basis, introducing a diagonal flow whose exponents vanish outside the block. The eigenvalue formula of `realSegmentTranslationTensor` reduces to the stated block sum by reindexing over the disjoint union of the blocks.

For a diagonal fixed by conjugation combined with $\sigma$, `blockPairedRealCoordinates` supplies a real direction. Comparing the slope from `TranslationFrame.slope` with the derivative of the scalar exponential proves the formula on this real form. Decomposing an arbitrary diagonal into a fixed diagonal plus $\mathrm i$ times a fixed diagonal gives the result by complex linearity.
