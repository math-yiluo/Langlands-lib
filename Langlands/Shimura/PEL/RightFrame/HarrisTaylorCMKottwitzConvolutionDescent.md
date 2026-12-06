# Convolution factorization of a Harris quotient test

The quotient convention comes from Kottwitz §4, printed p. 660. The
decomposition in `HarrisKottwitzSplitCentre` and the coordinates in
`HarrisTaylorCMKottwitzSmoothLift` identify the adelic group with
\(P \times H\), where \(P\) is the group of positive real scalars and
\(H = G_1 \times G(\mathbb A_f)\).
The cutoff `kottwitzRadialCutoff` is a smooth bump around \(1\), divided by
its integral for the chosen Haar measure on \(P\). Its support lies in
\([1/2,3/2]\), and its integral is positive before normalization.

The theorem `exists_kottwitzQuotient_sum_convolution` assumes connected
reductivity of the rational group scheme. It also assumes that \(H\) is
Hausdorff, locally compact and second countable, and takes a specified
Haar measure on \(H\). It factors \(f|_{G_1}\,v\) into a finite sum of
convolutions for that measure. Here \(f\) is a real test with prescribed
central covariance and \(v\) is a continuous compactly supported finite
adelic test invariant under an open level on each side.

Connected reductivity supplies relative smoothness for the radial lift and
the hypothesis for adelic Dixmier–Malliavin. This yields a finite sum of
convolutions of compactly supported continuous functions on the adelic group.
The split coordinate equivalence carries the full adelic Haar measure
to a scalar multiple of the product of the chosen measures. Fubini and left
invariance show that integration over \(P\) takes each convolution for the
product measure to the convolution of the two partial integrals on \(H\).
These partial integrals are continuous and compactly supported. The overall
Haar scalar is included in one factor of each convolution. The radial
integral of the lift itself is \(f|_{G_1}\,v\).

The quotient convention is described in Robert E. Kottwitz, *On the
\(\lambda\)-adic representations associated to some simple Shimura
varieties*, Inventiones Mathematicae **108** (1992), §4, printed p. 660.
The convolution factorization on the adelic group is
`Langlands.Global.AdelicDixmierMalliavin`.
