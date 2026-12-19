# Summable trace estimates from a common smoothing operator

Let $W_i$ be a pairwise orthogonal family of complete subspaces in a complex
Hilbert space $H$. Write $P_i:H\to W_i$ for orthogonal projection and
$S_i=P_i S P_i^*$ for the compression of a fixed trace-class operator $S$.
`KPTraceSummable.compression_bounds` proves that there are summable
nonnegative numbers $c_i$ such that

$$
 |\operatorname{tr}(T S_i)|\le c_i\|T\|
$$

for all bounded operators $T$ on $W_i$. Neither density of the sum of the
subspaces nor invariance under $S$ is required.

The proof factors $S=XY$ with both factors Hilbert–Schmidt. Bessel's
inequality for the projections follows by expanding the squared norm of
the error in a finite orthogonal sum. Apply this inequality to each image
of a Hilbert basis vector under $X$ and sum over the basis. This bounds
all finite partial sums of $\|P_iX\|_{\mathrm{HS}}^2$. The same argument
works for $Y^*$. The products of the two projected Hilbert–Schmidt norms
are thus summable, and `TracePairingBound` gives the required estimate on
$(P_i X)(P_i Y^*)^*$.

`KPCompressedSmoothing` specifies $S$ and a family $D_i(x)$ with measurable
vector orbits and uniform power decay of order $q$. Its `input` is
$D_i(x)S_i$. For a common finite dimensional real normed parameter space
$E$ with additive Haar measure, `traceSummable` applies the product estimate
of `KPSmoothedTraceSeries` to $B_i(x)D_i(x)S_i$. The multipliers $B_i(x)$
need measurable matrix coefficients and uniform growth of order $p$, with
$q-p>\dim E$. The common integral weight times the summable pairing bounds
gives absolute convergence across all labels.
