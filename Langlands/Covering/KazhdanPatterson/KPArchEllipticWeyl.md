# Weyl normalization in real elliptic coordinates

`elliptic_square_orbital` compares the orbital integral of a continuous bi-unitary function $f$ and that of the half-angle transfer evaluated on squares. Both use the same right-invariant regular measure on the centralizer quotient of the original matrix. The matrix is assumed conjugate, in the real group model, to a complex scalar matrix $g$ with nonzero upper off-diagonal entry. Its trace must be nonzero so that the square is regular too.

Write $s$ for the trace after dividing by the positive square root of the determinant, and $b=\sqrt{4-s^2}$ for `ellipticEndpoint`. For the complex scalar form the determinant is positive and $4-s^2$ is the square of twice the normalized upper off-diagonal entry. Hence $s^2<4$. The normalized trace of the square is $s^2-2$, also strictly between $-2$ and $2$. By `weylDiscriminant_fin_two`, the endpoint in each case is exactly the square root of the absolute Weyl discriminant.

Direct matrix multiplication gives `frame_skew_sq`. The square of the normalized skew entry of $Q(z)^{-1}gQ(z)$ is $(bH(z))^2$, where $H$ is `ellipticHeight`. Its trace and scale are unchanged by conjugation. The polar length identity and bi-unitary invariance express $f$ through its profile at the excess $(bH(z))^2+s^2-4$. For the square, `halfTransfer_polar` gives the half-angle profile with the original logarithmic scale and the new trace and endpoint.

`integral_ellipticQuotient` now gives the two ray integrals with the same constant after multiplication by their respective Weyl factors. `halfProfile_elliptic` identifies the ray integrals. Conjugation invariance of the discriminant transports this equality to the initial coordinates.
