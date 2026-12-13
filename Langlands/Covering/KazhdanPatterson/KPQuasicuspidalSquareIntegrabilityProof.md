# Essential square-integrability from compact support

`kpQuasicuspidalSquareIntegrability` proves
`KPQuasicuspidalSquareIntegrabilityStatement` for all positive ranks.

Take a central character by irreducibility. As in
`KPRankOneSquareIntegrability`, the open kernel of this character allows a
real determinant twist making it unitary. Let H be the kernel of determinant
order. The twist is trivial there because the residue-normalized absolute
value of the determinant is one.

Restrict an arbitrary smooth dual vector of the twisted representation to H.
The two actions coincide on H, so this gives a smooth dual vector for the
original restricted action. Quasicuspidality then gives compact support on H
for every corresponding matrix coefficient by
`hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker`.

The finite index argument here adapts the one in
`CoverQuasicuspidalUnitarization`. The centre contains a lift of determinant
order rn by `exists_center_kpDeterminantOrder_eq`. Thus H times the centre
contains the kernel of determinant order reduced modulo rn, and has finite
index. The norm of the twisted coefficient therefore has compact support on
the quotient by the centre. It is continuous, hence belongs to L² for every
Borel Haar measure on this quotient.
