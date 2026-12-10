# From selected places to the global normalized scalar

`HasKPSelectedSphericalContinuation` asks for a holomorphic continuation on the
normalization strip of the selected-place integral multiplied by the
reciprocal local L-factors at the selected finite places and all infinite
places, over the inversions of the Weyl element. The identity with the
ordinary selected-place integral is required on a right part of the dominant
chamber.

`kpNormalizedFlatContinuation_of_selectedPlaces` assumes this continuation
and a factorization of the full scalar as the ordinary selected-place
integral times the partial spherical quotients. The completion identity and
the Hecke functional equation replace each partial quotient multiplied by
\(\Lambda(s+1)\) with
\(\Lambda^\vee(1-s)\,E(s)D_S(s)/D_S(s+1)\). Thus the global normalized scalar is
the continued selected-place expression multiplied by the product of
\(E(s)/D_S(s+1)\). The strip inequality gives
\(\beta+\operatorname{Re}(s+1)>0\) for each inversion, so the denominators are
nonzero there.

The right chamber with all root arguments beyond the finite set of
thresholds is open and nonempty. Along the line in the direction
\((0,1,\ldots,r-1)\) through any parameter, every inverted root has nonzero
slope. The codiscrete conditions for the functional equations therefore
hold simultaneously on a dense set in parameter space. Their loci are also
open. This yields the cross-multiplied identity on a neighborhood in the
right chamber. The chamber identity theorem extends the equality to every
regular point of the dominant chamber.

The comparison implements the product argument in Kazhdan and Patterson,
*Metaplectic forms*, §II.1, pp. 109–112, using Tate's normalization of the
completed Hecke L-functions.
