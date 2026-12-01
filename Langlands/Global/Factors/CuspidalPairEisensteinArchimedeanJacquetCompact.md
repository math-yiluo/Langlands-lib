# Compact parabolic covariance

`infinite_eq_leviEmbedding` identifies the archimedean projection of an adelic compact parabolic element with the embedded archimedean Levi part. On each archimedean factor, the inverse of the unitary or orthogonal matrix is its conjugate transpose. Its inverse is also in the upper block parabolic, so the upper off-diagonal blocks of the original matrix vanish. Membership in the two opposite parabolics puts the original archimedean matrix in the block-diagonal Levi.

`compactDatum_mul_infinite` substitutes \(\kappa q\) for \(\kappa\) in the compact Levi integral, where \(q\) is the archimedean Levi part of the compact parabolic element. Right invariance of the Haar probability measure changes left multiplication of the compact argument into right multiplication of the Levi argument by \((q,1)\).

The covariance is derived from the compact datum in `CuspidalPairEisensteinArchimedeanJacquetDatum`. It supplies the archimedean part of the compact-picture covariance in the Library's adelic lift of archimedean data. The lift takes the place of the factorization into local Whittaker functions in Shahidi, *On certain L-functions* (1981), proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57).
