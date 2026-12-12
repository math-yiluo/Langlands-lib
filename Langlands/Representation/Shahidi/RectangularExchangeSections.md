# Evaluation of the source section in the rectangular exchange

For ordered sizes \(r\) and \(c+r\) with \(c>0\), a Schwartz–Bruhat function on the rectangular coordinates and a pure tensor determine a smooth normalized source section on the open cell. Its source Jacquet integrand multiplies the scalar function by the inverse corner character. The section vanishes at points with singular square pivot in the exchanged coordinates, by the invertibility criterion for the lower cell.

For an invertible pivot \(g\), normalized parabolic covariance gives `rectangularExchange_scalarIntegrand`. The first Levi block contributes the central character at minus one and a matrix coefficient at \(g^{-1}\). The second Levi block has determinant norm \(|\det g|\), so the two spectral twists combine to \(|\det g|^{-s}\). The scalar weight includes the half-modulus \(\sqrt{|\det g|^{-(2r+c)}}\).

For a Whittaker functional on the second block, its extra upper radical acts through the corner character on the new lower coordinate. This gives `rectangularExchange_scalarIntegrand_whittaker`, with the same inverse corner character as on the source cell. The calculation implements the integrand substitution in Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), Proposition 4.5, at \(c=1\).
