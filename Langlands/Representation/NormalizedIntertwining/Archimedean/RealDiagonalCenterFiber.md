# The diagonal parameters above a real infinitesimal character

`RealDiagonalCenterFiberStatement` describes the fiber used in `RealDiagonalCenterSeparation`. Let \(B\) be a block shape of total rank \(N\), and let \(\mu\) give diagonal coordinates on its Levi. The diagonal character composed with `realInducedCenterProjection B` equals the paired normalized character for \(\lambda\) and any given involutive pairing precisely when the multiset union over the blocks of
\[
  \{\mu_{ij}-\operatorname{blockHalfExponent}(B,i)-\rho_{B_i}(j)\}_j
\]
is the multiset of entries of \(\lambda\). Multiplicities are retained. The block supports in this formula include any spectral twists already present in the coordinates.

This criterion is derived from the compatibility of the diagonal center polynomial with block projection and the permutation criterion for paired characters. `ordinary_unit` identifies the two ordinary matrix coordinate maps on generators of the enveloping algebra. `realPairedCharacterCoordinates` and the single-place diagonal formula then express the paired character in product coordinates. The projection formula `diagonalCenterPolynomial_blockProjection` renames the diagonal variables, so evaluation gives the parameter obtained by concatenating the block coordinates and subtracting the ambient half sum of roots. At block position \((i,j)\), this half sum splits as the local half sum plus the block half exponent by the formula for the position index. Finally `realPairedNormalizedCharacter_eq_iff` reduces character equality to permutation, and summation over the block index equivalence gives the displayed multiset formula.
