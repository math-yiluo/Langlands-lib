# Compact-form volumes for the Harris group

`definiteUnitaryEquiv` identifies the compact inner form's definite unitary points with the product of the definite unitary groups at the real places. The equivalence combines the component matrix units into a unit in the product algebra. It carries a point centralizer to the corresponding centralizer in the product and identifies the skew commutant with the product centralizer Lie algebra.

At a torus point with nonzero Vandermonde, `pointCentralizer_torusPoint_eq_diagonalTorus` identifies the centralizer with the diagonal torus. The Lie algebra consists of the imaginary diagonal matrices by `mem_centralizerLie_angleMatrices_iff`. The identity `torusLie_eq_range_torusAngleMap` expresses this as `centralizerLie_torusPoint_eq`.

The volume comparisons apply `CompactFormMeasure.volume_eq` to the measure obtained by transporting the product centralizer measure back along `definiteCentralizerEquiv`. The characteristic polynomial assumption identifies the required spectra, and the centralizer equivalence preserves the matrix-valued chart and hence its trace density. At a regular angle the same argument applies with the diagonal torus measure. For existence at a positive density, the proof transports and rescales normalized Haar measures from the compact centralizer of the given torus point and from the compact centralizer of a regular torus point. Angles given by the index divided by the matrix size supply the regular point.

The centralizer equivalence at a regular definite point also makes the diagonal torus compact. A Haar measure on it therefore has positive finite mass.
