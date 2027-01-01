# Matching the multiplier of the ordinary row

`SignedRowContractionStatement` specializes the weighted comparison of
`RowContractionStatement` to an involution of a general linear group. It
combines the transporter and norm polynomial calculation in
`SignedNormFiberStatement` with the local volumes of `SignedCentralizerMass`
and the formula `Tempered.DirectProduct.Pieces.absolute`.

Use a chart $e$ for a group $H$ embedded by $\iota$ in the fixed subgroup,
and an injective equivariant linear map $i$ on the chart space $T$. The
matrix of $g(x)=\iota(e(x))$ is $\exp(i(x))$. Take a region $U$ where both
$x$ and $t^2x$ are in the chart and a tensor lift given by `TwistedFibers` on
a domain containing its image. The rows have normalized quotient measures
and complete finite class systems. Either both loci miss their respective
regions, or the two matching loci are the fibers of the norm characteristic
polynomial at $g(v)^2$ and $g(t^2 v)^2$ for a common $v\in U$ with separable
Lie characteristic polynomial.

Write $l$ for the positive Haar modulus of $t$, viewed in $\mathbb C$.
For each pair of representatives transported to $g(x)$ and $g(t^2 x)$,
require local mass coefficients $m,m'$ in the same chart on the kernel of
$A(x)$, relative to the same self-dual Haar measure, with $m'>0$. The
weights must be $\tau m$ and $\tau m'$ times the respective absolute
factors, with the same additive and Whittaker data in the formula. Assume
the reduced factors agree and the source and target square roots of the
discriminants scale by $l^d$ and $l^{d'}$, respectively. These are
hypotheses on the pieces, with no construction of root or pairing data.

If $\dim_F T=d+r$, the weighted sum of twisted orbital integrals of the
tensor lift of `regularDilation d t` applied to any test supported in $U$
is $l^{-(d'+2r)}$ times the initial sum on the lift of that test. The
factor $l^{d-d'}$ from the absolute formula combines with
$l^{d-2(d+r)}$ from normalized dilation. This gives the scalar of raw
ordinary orbital integrals for dilation degree $d'$ in dimension $d'+r$.
The statement does not assert existence of a transfer or identify a
specific endoscopic datum satisfying the hypotheses.
