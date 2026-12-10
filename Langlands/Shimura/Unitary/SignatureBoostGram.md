# Gram factor of the rectangular boost directions

`signatureBoostLieBasis` takes the real and imaginary matrix units in the
rectangular block and bases of the two compact skew-Hermitian blocks. It
assembles them in the standard signature Lie algebra.

The trace splitting from `SignatureBoostLieCoordinates` makes the Gram matrix
block diagonal. The compact blocks keep their own Gram matrices. In the
rectangular block, the two real directions at each entry are orthogonal with
squared trace length two. Taking the square root of the absolute determinant
gives the product of the compact trace densities times
\(2^{\min(n,r)(n-\min(n,r))}\).
