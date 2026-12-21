# Standard parabolics of split odd special orthogonal groups

`SplitBC.OddOrthogonal.flag_standard` proves an inclusion of subgroup
functors over every characteristic-zero field. The parabolic of the
generic cocharacter of the [odd chart](OddOrthogonalRationalChart.md)
is contained in that of each standard isotropic flag.

For the full flag of rank $n$, the labels in antidiagonal order are
$i-n$ for $0\leq i\leq 2n$. They are strictly increasing and change
sign under reversal. Their negatives on the first $n$ coordinates
are exactly the exponents of the generic cocharacter. Hence
`generic_embedding` is the [diagonal formula](OddOrthogonalRationalFlags.md)
for the full flag. The same formula for a partial flag uses a weakly
increasing label.

`SelfDualBlocks.diagonal_parabolic_le` works over any commutative base
ring. For two exponent vectors $e,f$, suppose $f_i<f_j$ always implies
$e_i<e_j$. The matrix vanishing conditions for the parabolic of $e$
then imply those for the parabolic of $f$ on each test scheme. This
applies to the two negative labels by strict monotonicity of the first
label and monotonicity of the second. Pullback along the closed embedding
gives the claimed inclusion. Separately, `chart_rank` uses the integral
character coordinates to compute the rank of the chart torus as $n$.

Over a finite extension of $\mathbb Q_p$, `dynamicModel K i` gives the
[dynamic model](../CoTempered/DynamicModel.md) of the
[single-cut Levi](SplitBCSingleCut.md) for the initial $(i+1)$-space.
It uses the flag cocharacter, the three rational point comparisons and
the scalar evaluation in the product coordinates. The index $i$ ranges
over `Fin n`, so there is no such index in rank zero.

These are deductions from the split odd matrix and flag descriptions
for the conventions of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17, Appendix A.3
pp. 140–141 and Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
