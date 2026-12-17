# Resultant degree and inertia on a split endoscopic arc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10.3, p. 21,
defines the resultant divisor using half the complementary roots.
Lemma 3.11.2, p. 54, compares local dimensions. This module establishes
the discriminant and conductor calculations in that comparison.

For a root subdatum \(H\) of \(G\) on the same character and cocharacter
lattices, `transferArc` composes an arc on the base of \(H\) with
the inclusion of invariant rings. `endoscopicResultant` is the invariant
whose underlying polynomial is the product of the linear forms for one
root of each complementary pair. `resultantOrder` takes the order of
its value on the arc. All degree formulas require the pulled back ambient
discriminant to be nonzero.

`transferArc_factorization` applies `toralTransferFinite` to the chosen
half and evaluates the resulting invariant polynomial identity. The
endoscopic discriminant and resultant are then both nonzero.
`discriminantOrder_transfer` takes orders, so the sign contributes zero
and the squared resultant contributes twice its order. Thus
\[
  d_G=d_H+2r .
\]
`resultantOrder_independent` follows by cancelling in this identity
for two choices of the half.

An endoscopic cameral lift is also an ambient lift. Over an algebraically
closed field in good characteristic for both bases,
`exists_common_cameral_lift` obtains a lift with two free orbits by
applying `cameralMonodromyOfRegularArc` twice. Uniqueness in the free
ambient orbit gives `cameralMonodromy_transfer` by the Weyl group
inclusion. The action on the character lattice is unchanged under this
inclusion, as is the contragredient action on the toral Lie algebra.
Equality of the fixed spaces gives `cameralConductor_transfer`.

`lieDefectDimension_transfer` assumes the two instances of
`LieDefectIndexStatement` and finiteness of the cameral algebras over
the disc. With \(\delta\) the dimension of the invariant normalization
defect, the index formula of §3.7.5, p. 47, reads \(2\delta+c=d\).
Using the common lift and equal conductors gives
\[
  2\delta_G-2\delta_H=d_G-d_H=2r ,
  \qquad \delta_G=\delta_H+r .
\]
The factor of two in this calculation follows from §§1.10.3 and 3.7.5.
The intermediate discriminant difference in the proof on p. 54 must
be halved to obtain the dimension difference. Relating these defects
to the dimension of the Picard kernel is a separate step.
