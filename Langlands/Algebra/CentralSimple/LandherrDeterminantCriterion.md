# Reduced-norm criterion for the finite places in Landherr's theorem

At a nonsplit nonarchimedean completion, use the actual involution chart
with Hermitian Gram matrix \(H\). If a symmetric unit \(y\) has chart
matrix \(Y\), then \(HY\) is Hermitian. Its determinant differs from
that of \(H\) by the relative reduced norm of \(y\). When that ratio
is a quadratic norm, `exists_congruence_of_det_ratio_norm` produces an
invertible matrix \(P\) with \(P^*HP=HY\). Transferring \(P\) through
the involution chart gives the product \(x\tau(x)=y\).

`numberFieldLandherr_of_finiteNorm` applies this result at the nonsplit
finite places and the split-idempotent factorization at the split finite
places. The supplied isometries at the infinite places complete the
hypotheses of `numberFieldLandherr`.

The local classification by dimension and determinant class is used in
M. Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969),
§5.7, printed p. 87 (PDF p. 93). The global application to the unitary
similitude comparison appears in R. E. Kottwitz, *Points on some Shimura
varieties over finite fields* (1992), §7, printed pp. 393–394.
