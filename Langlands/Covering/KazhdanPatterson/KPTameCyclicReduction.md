# From cyclic induction at principal units to tame unit transfer

`kpUnitHeckeUnrestricted_of_tameCyclicUnit` proves that
`KPUnitHeckeUnrestrictedStatement` follows from `KPTameCyclicUnit` over
every characteristic-zero nonarchimedean local field in the statement.
The premise is cyclic induction matching of the two maximal compact
indicators at regular elliptic principal units in the specified unramified
extensions. This implication does not establish that matching premise.

The proof combines the reductions for the two transfer factors with
restriction of scalars. `kpUnitHeckeUnrestricted_of_nonsplit` and
`kpTameEllipticReduction` reduce the identity to a regular elliptic
Jordan pair with nonsplit torsion. `kpTameEllipticUnit_of_character`
expresses the sign using the norm character applied to the root-sum
discriminant when the norm index is even.

To apply `kpTameEllipticRestriction`, the proof first checks that this
relative unit comparison pulls back along simultaneous integral
conjugation. The two Weyl factors and the root-sum discriminant are
invariant. The extra character in `kpRelativeUnitConjugation` is trivial
because the determinant of the conjugator is a unit.

In the resulting restriction coordinates, `kpTameTransferData` gives the
cyclic generator, a circle-valued model of the character, and a unit
sign eigenvector. `kpTameTransferFactorTwo` identifies the sign with the
second factor of cyclic induction. `kpTamePrincipalMatching` supplies
the comparison with the first factor incorporated into the Weyl
normalizations. No matrix rank bound enters this reduction.
