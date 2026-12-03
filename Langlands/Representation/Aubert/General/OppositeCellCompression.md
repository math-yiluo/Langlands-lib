# Detecting opposite-parabolic cell vectors in quotient Jacquet modules

Let \(f\) be an identity-centered cell function at the compact open
level \(K\), supported on \(P K\) for the parabolic used for
induction. Assume \(P\) meets the other radical \(U\) trivially
and elements of \(K\) factor with right component in \(K\cap U\).
Let \(a\in P\) normalize \(U\), contract \(K\cap U\) into itself,
and act by a nonzero scalar \(z\) on the inducing vector.

The translated cell is the cell at \(L=K\cap aKa^{-1}\) with inducing
vector multiplied by \(z\). The right factor of its decomposition
lies in \(L\cap U\), by uniqueness of the \(P U\)-factorization.
For the translation identity, evaluate at points of \(P L\) by
covariance. A nonzero translated value outside \(P L\) would give a
factorization with right component in \(a(K\cap U)a^{-1}\), which
lies in \(L\cap U\).

The cell at level \(K\) with vector multiplied by \(z\) is the sum
of translates of this smaller cell by representatives of
\((K\cap U)/(L\cap U)\). Averaging over \(K\) identifies the average
of the smaller cell with \(z/[K\cap U:L\cap U]\) times the original
cell. The index is finite and nonzero.

In any smooth quotient, a vector whose \(U\)-coinvariant class
vanishes belongs to the span of finitely many \(U\)-relations.
If a translate conjugates the finitely many radical elements into
\(K\), the \(K\)-average kills that translated quotient vector.
Naturality of averaging and the nonzero scalar average identity
then force the original quotient vector to vanish.
The finite-relation argument works for any nonzero image under an
intertwiner.

The proof uses the actual cell functions and their finite coset
decomposition from `SecondAdjointnessCell`, with the finite
coinvariant-relation argument from `StablePairingAsymptotics`.
