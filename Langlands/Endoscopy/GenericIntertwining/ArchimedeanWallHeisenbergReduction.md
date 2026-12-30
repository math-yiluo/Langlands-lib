# Principal reduction allowing multipliable roots

This module combines the affine comparison, the count of real coordinates and the change of additive character for the wall normalization in AGIKMS, Appendix A.6, p. 151. The reduction is conditional on explicit representation, coordinate and character data.

The [three rank-one models](ArchimedeanWallHeisenbergMixed.md) and their [coordinate counts](ArchimedeanWallHeisenbergCount.md) supply the fine wall tests and dimensions. For one prescribed wall `Wall.PrincipalReductionWithHeisenberg` consists of the following data.

* An inner parabolic, irreducible unitary coefficient, exponent and principal graph relating the given representation to that induction.
* Refined root bases whose ambient vectors include the given root vectors, and a fine spectrum with trace axes.
* At standard scale $k=1$, mixed split real, complex and multipliable root data for the refined coefficient, or at $k=\sqrt{2}$, complex root data for it.
* A match of positions for the fine spectrum and the specified wall spectrum along the given axis.

`PrincipalReductionWithHeisenberg.fine` gets the coordinate counts and fine tests from the rank-one models. For a lift with representative one, `coordinates` chooses the target refinement by `commonGraph` and counts the matched lists. `tests` uses `PrincipalGraph.tests_of_positions` for irreducible unitary data on a nonzero trace axis with nonempty collinear inversions. It transfers both measures to the prescribed bases. For this transfer [`rootVolume_of_vectors`](ArchimedeanWallReduced.md) compares the inversion bases by range inclusion for labels with equal representatives. This leaves their additive Haar measures equal, hence also their quotient measures.

`RootSpectrum.PrincipalWallsWithHeisenberg` asks for such a reduction at each oriented adjacent crossing, using the standardized outer spectrum. The reduction can depend on the crossing. `counts` recovers the dimension of each reverse space since standardization preserves the count. `standardTests` uses trace axes and the adjacent sign change to supply the trace and inversion hypotheses of the single-wall calculation.

`WallBlock.AtScale` specifies the relative change $r$ per real coordinate. For a real character parameter $a$ it requires $r=\sqrt{|a|}$. For a complex one it requires $r^2=\lVert a\rVert$. The volume ratio of a term is $r$ raised to its coordinate count. Multiplying over the list and using `counts` proves `PrincipalWallsWithHeisenberg.volumeMatch`. Thus `wallTests` applies `changeCharacter` at scale $rk$ under these termwise conditions. With nonzero total scale and Cartan paired bases, `system` applies `system_of_tests` to obtain the integral system for the original multiplier.

The results do not construct principal graphs matched to a particular tempered parameter. The fine rank-one alternatives require split real or complex root homomorphisms or the exponential frame data of `HeisenbergRootData`.
