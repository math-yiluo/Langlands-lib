# Cohomological degree of a real block parabolic

The compact part of the nilradical in the paired flags of Mœglin–Waldspurger I.7, printed pp. 626–628, has coordinates in the strictly upper degree blocks. The Cartan involution identifies the coefficients at \((i,j)\) and \((\sigma j,\sigma i)\) with opposite signs. A fixed coordinate vanishes. Every two-element orbit contributes one free coefficient, selected by the smaller row index.

`blockRealCohomologicalDegree` transports this coordinate calculation through the paired complex Lie algebra chart. It computes the degree of `VoganThetaParabolic` as the cardinality of those free coordinates.
