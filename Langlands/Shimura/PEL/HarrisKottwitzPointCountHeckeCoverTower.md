# Congruence transitions for the common tame Hecke covers

Let \(U_r\) be the single-place coefficient level at exponent \(r+1\),
\(W=U\cap gUg^{-1}\), and \(N_r=U_r\cap gU_rg^{-1}\).
`cmHarrisPointCountHeckeFrameGroups` uses the groups \(W/N_r\).
The transition from \(i\) to \(j\) is induced by the identity of \(W\),
using \(N_i\subseteq N_j\). The two natural maps from these groups to
the coefficient congruence quotients are induced by inclusion and
conjugation by \(g^{-1}\), respectively.

`cmHarrisPointCountHeckeFrameCovers` equips the common finite geometric
tame torsors over the represented point-count model at \(W\) with their
transition maps. Each transition is the represented forgetting map
\(N_i\to N_j\) transported through the normal-cover model comparisons.
The level arrows for forgetting and for inverse deck translation
commute, which proves equivariance after checking a representative of
each quotient class.

`cmHarrisPointCountHeckeLeftFrameMaps` and
`cmHarrisPointCountHeckeRightFrameMaps` assemble the two frame lifts
into equivariant morphisms to the corresponding pullbacks of the
coefficient cover tower. On the first fibre coordinate, naturality
follows from the square of represented level maps and the comparisons
with the coefficient covers. On the second fibre coordinate, both
composites are the projection to the model at \(W\). These constructions
use the Hecke intersections in `HarrisKottwitzPointCountHeckeFrames` and
the two frame maps in `HarrisKottwitzPointCountHeckeCovers`.
