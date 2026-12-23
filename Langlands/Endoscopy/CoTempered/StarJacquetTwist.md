# Determinant comparison for divided Jacquet powers

`StarJacquetTwistStatement` is a compatibility lemma for using the
derivatives of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Definition C.2.1 and §§7.2–7.6, on the full group. Its formulation on
a disjoint union of irreducible classes is internal to the packet table.

Suppose each group has a character equal to $1$ on its specified identity
component and $-1$ elsewhere. On each chosen parabolic it kills the radical
and on the Levi it is the pullback of the residual character through the
second projection. These are the hypotheses of `TableJacquetData.Signs`.
Assume the Jacquet operators count actual Jordan–Hölder multiplicities.

Take two keys with regular Haar measures and any determinant twists on
their spectra in the sense of `ECR.Spectrum.DetTwist`. For every label,
segment length and exponent $n$, the matrix obtained by restricting the
$n$th power to the two group fibers and dividing by $n!$ intertwines the
two permutations. With determinant actions on the two packets, the matrix
therefore admits a `TwistComparison`, including the component test laws on
the target. Neither divisibility of the natural coefficients nor a
character transfer identity is needed for this commutation statement.
