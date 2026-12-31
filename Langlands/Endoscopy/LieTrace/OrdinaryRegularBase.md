# A rank bound for a regular base in ordinary transfer

`Weighted.ordinaryRegularBound n` is the maximum of `eventualBound n` from
`GoodPrimeProof` and $7^n$. For a based datum of character lattice rank at
most $n$ and a finite field of characteristic strictly greater than this
bound, `ordinaryRegularBound.sufficient` gives both hypotheses of
`ToralPoint.exists_unramifiedRegular` for an action of a finite group.
The Weyl group order is invertible by the good prime criterion
`WaldspurgerGood.weyl_order`. The number of roots is strictly smaller than
the field size by the following count.

`card_roots_le_seven_pow` associates to a root its pairings with the simple
coroots. Each pairing is in $[-3,3]$ by the crystallographic possibilities
for a reduced root datum. Equal tuples give equal pairings with every coroot
because simple coroots span all coroots. In particular each root pairs to
$2$ with the coroot of the other, so the roots coincide. The simple roots
are linearly independent, hence there are at most $n$ coordinates. This
proves the claimed upper bound $7^n$ even with an empty root system.

For ordinary row models over a characteristic zero local field with this
bound on rank and residue characteristic, `RowModels.regularBase` applies
the unramified point construction to the parameter action. The result of
`regularBase_of_unramified` is a parameter whose ambient base has a rational
conjugate in the model lattice and discriminant factor one.

`RowModels.classParameters_of_alignment` also assumes ordinary geometry,
trivial twist and cocycle, absolute normalization on integral ambient
points of discriminant factor one, and a cover alignment satisfying
`MatchesPairing`. It applies `normalized` at the regular base just obtained,
then `classParameters_of_normalized` to deduce `OrdinaryClassParameters`.
The construction of the models and the alignment is separate.
