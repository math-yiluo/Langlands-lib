# Integral triangular reduction in the geometric chart

`exists_mul_mem_upperTriangularPoints` constructs a right correction
\(k\) of multiplier one such that \(k\) is in the integral level and
\(gk\) is upper triangular at every label. This is the matrix
triangularization step of the Iwasawa decomposition for the chart.

At a label \(i\) the matrix of \(g\) and its inverse are defined over
`iwasawaLabelField`. The proof uses the restriction of the geometric
valuation to that field. If the conjugate label lies in a different
orbit under the Galois group fixing the coefficients, the general
linear Iwasawa lemma gives a correction integral together with its
inverse. If the conjugate belongs to the same orbit, a Galois
transporter gives the involution of the labelled field. The geometric
similitude equation at \(i\) is then the similitude equation for the
antidiagonal form over that field. The antidiagonal Iwasawa lemma gives
an integral isometry as the correction. Its inverse is the adjoint
and is integral as well.

Write \(U_i\) for the correction at label \(i\). The required
conjugation rule sends \(U_i\) to the reverse transpose of \(U_i^{-1}\).
The Galois action on entries commutes with this rule. Both actions
preserve the integrality and triangularization conditions. The
ordinary label stabilizer fixes a correction over the labelled field.
When an element takes the label to its conjugate, the isometry equation
for the correction supplies the conjugation rule. Thus the product of
the coefficient-fixing group and the group of order two transports
the choices at orbit representatives to a single equivariant tuple.

The conjugation rule gives the matrix similitude equation with
multiplier one. `GeometricChart.exists_pointMatrices_of_equivariant`
descends the tuple to a point over the coefficient field. Its
coordinates and those of its inverse are integral, which gives
membership in `integralLevel`. Multiplication in the geometric chart
then gives the upper triangular point \(gk\).
