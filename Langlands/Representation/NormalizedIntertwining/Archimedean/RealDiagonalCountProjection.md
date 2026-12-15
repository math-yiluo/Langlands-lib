# Localizing by exterior counts

`RealDiagonalCountProjectionStatement` concerns a representation of a two-block matrix Lie algebra on `W`, a subspace `T` stable under the enveloping center, and a finite spanning family of subspaces `U i`. Each subspace carries two ordinary counts and two dual counts. Each pair adds to `r m`, and pieces with both counts zero on the second block must lie in `T`. No direct sum is required.

`RealDiagonalCountBound` is the hypothesis on a single block. If its normalized character vanishes on all block center elements whose corrected actions annihilate `U i`, the shifted real support with the specified padding has a `RealDiagonalWeightSpectrum` description with the indicated counts. Assume this for the first block with parameter `t + m` and no padding, and for the second with parameter `u` and padding `pad`.

For positive lengths `r,l` and `0 ≤ u ≤ t` with `|b − b'| ≤ t − u`, consider a Levi parameter whose total normalized real support with this padding gives the two original pairs of strings. Then a Levi central element has nonzero value there and sends `W` into `T`.

`realDiagonalCountProjection` constructs the local operator used in `RealDiagonalOneBlockImage`. On each piece take an annihilator with nonzero value if one exists. Otherwise `realDiagonalBlockCenter_character` and `realDiagonalBlockCenter_eq_iff` identify the parameter and support on each block, so both count bounds apply. `realDiagonalWeightSpectrum` forces the second block's counts to vanish. The piece lies in `T`, and the identity suffices. Multiply all the chosen central elements. Their product still has nonzero value, and for each piece one can put its own element on the right, acting first. Stability of `T` and the spanning hypothesis complete the proof.
