# Real and finite factors of the counting covolume

Let \(\tau\) be an involution of a nonzero finite-dimensional
\(\mathbf Q\)-algebra. Write \(I_1\) for the real similitude slice with
multiplier \(\pm 1\) and \(I_f\) for its finite adelic similitude group.
Suppose \(I_1\) is compact. `SliceCovolumeFactorizationStatement` says that
the covolume of the rational image in \(I_1\times I_f\) is the
\(\mu_R\)-mass of \(I_1\) times the covolume of the rational diagonal in
\(I_f\). The left quotients are Borel and the measures on both quotients
are compatible with counting on the corresponding rational image. The
ambient measures are the slice product of \(\mu_R\) and \(\mu_F\), and
\(\mu_F\), respectively. Both factor measures are finite on compact sets,
and the finite quotient has finite mass.

The proof `sliceCovolumeFactorization` identifies the adelic slice with
the product of the real slice and the finite adelic group. Under this
identification the slice product measure becomes the product measure,
and the quotient homeomorphism transports counting compatibility by
`isCompatible_map_count`. Projection on the finite factor is injective
on the image of the discrete rational subgroup because scalar extension
from \(\mathbf Q\) to its finite adeles is injective on points.
`compactFactorCountCovolume` then gives the mass formula on the product.
Mapping the quotient measure by the homeomorphism preserves its total
mass.

`regularEllipticSliceCovolumeFactorization` applies the formula to the
centralizer algebra of a rational point with regular elliptic real
image. The centralizer slice equivalence identifies its real slice with
the compact centralizer of the normalized real point. This accounts for
the compact real mass when the counting covolume on the finite adeles is
compared with the counting covolume on the full slice in Kottwitz's
geometric sum (*Inventiones Mathematicae* **108** (1992), §§4–5).
