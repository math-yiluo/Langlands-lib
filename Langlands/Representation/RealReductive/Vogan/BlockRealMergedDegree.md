# Degree change for merging two paired block flags

For four paired blocks of sizes \(p,q,q,p\), the equal-parameter flags in Mœglin–Waldspurger I.7, printed p. 626, compare the fine flag with the flag merging the first two and last two blocks. Under the compact nilradical dimension convention of `VoganThetaParabolic.degree`, the merge removes exactly \(pq\) coordinates.

The removed reversed-transpose orbits are indexed by a row in the first block and a column in the second block. Their reflected positions lie in the two negative blocks. `blockRealMergedDegree` counts those orbits and obtains the two parabolics from the paired grading construction.
