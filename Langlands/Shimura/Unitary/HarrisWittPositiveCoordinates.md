# Real coordinates for the positive Witt matrices

The signature form becomes the identity on the middle block in Witt coordinates, with the two endpoint basis vectors paired by the coefficient \(2\). The identity `wittConjugation_skew_iff` transports skew-adjointness between these two bases.

For a positive Witt matrix \(X\), the potentially nonzero entries are \(X_{ib}\) and \(X_{ai}\) for middle indices \(i\), and \(X_{ab}\) for the two endpoints \(a,b\). Skew-adjointness gives \(X_{ai}=-\overline{X_{ib}}/2\) and \(\operatorname{Re}(X_{ab})=0\). `wittPositiveMatrix` constructs \(X\) from \(w_i=X_{ib}\) and \(u=\operatorname{Im}(X_{ab})\). The coordinate identities prove that these parameters characterize all real skew-adjoint matrices with positive Witt support.

In the quadratic exponential \(1+X+X^2/2\), the first-to-last entry is \(iu-\sum_i|w_i|^2/4\). The two endpoint vectors also give a formula for the last diagonal entry after transforming to the signature basis. These formulas relate exponential coordinates on the radical to the radial group coordinate.
