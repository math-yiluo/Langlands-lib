# Pullbacks and the signed change of polarization

`harrisKottwitzVirtualChangePolarization` proves
`HarrisKottwitzVirtualChangePolarizationStatement`.

First consider a field acting on an abelian scheme up to isogeny over an
algebraically closed field, with every element self-adjoint for the given
rational polarization. A nonzero $a$ acts by a rational automorphism.
Associativity and the adjoint equality identify the form changed by $a^2$
with the pullback by this automorphism. Induction on sums of squares now
shows that the form changed by any nonzero sum of squares is rationally
polarizing. The induction skips zero summands and uses
`rationalPolarizationLaws` for pullbacks and for addition when both terms
are nonzero.

For the reference, restrict its commutant action to the fixed field.
Membership in that field gives precisely the involution equality needed
by `VirtualReference.adjoint`. Apply the preceding argument over the
algebraically closed residue field to the signed sum of squares from
`harrisKottwitzVirtualChangeSquares`. It is nonzero because the change is
a unit. Linearity gives the desired rational multiple, with scalar $1$ or
$-1$ according to the sign.
