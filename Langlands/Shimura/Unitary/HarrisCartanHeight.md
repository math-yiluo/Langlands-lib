# Squared Hilbert–Schmidt height of a normal conjugacy representative

`HarrisCartanHeightBoundStatement` bounds the squared Hilbert–Schmidt height of a normal matrix \(y\) by \(n\) times that of any conjugate \(x\) in \(\mathrm{GL}_n(\mathbb C)\). In the distinguished complex matrix chart this compares the height of a point with the height of its normal Cartan representative.

The proof uses the Euclidean operator norm. Applying Cauchy–Schwarz to each row acting on a vector gives \(\|x\|_{\mathrm{op}}^2 \le \sum_{i,j}|x_{ij}|^2\). Applying the operator norm bound to each coordinate unit vector gives \(\sum_{i,j}|y_{ij}|^2 \le n\|y\|_{\mathrm{op}}^2\). Conjugacy preserves the spectrum. Normality identifies the operator norm of \(y\) with its spectral radius, which therefore is at most \(\|x\|_{\mathrm{op}}\). Combining the three inequalities proves `harrisCartanHeightBound`.
