# Degree powers on minimal congruent quotients

`minimalCongruentQuotientMap_degree` and
`minimalCongruentLieQuotientMap_degree` compute the action of the
endomorphism \([d]\) on the minimal congruent quotients. It acts by
the \(d\)-th power on points and by \(d\)-fold addition on Lie classes.
Both formulas follow by evaluating the endomorphism on representatives.
Addition of Lie vectors corresponds to multiplication of their
dual-number points in the identity kernel.

If \(d\) is prime to the residue characteristic, its image in
the integer ring is a unit by reduction to the residue field.
At positive depth the \(d\)-th power on the point quotient is
injective. The quotient equality means the \(d\)-th power of the
ratio of two representatives belongs to the smaller subgroup.
The ratio belongs to the positive union, so
`minimalCongruentPoints_mem_of_coprime_pow` applies.

These identities give the quotient actions used in the restriction and
norm argument of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition B.6.6, for the weakly induced case of Proposition B.6.9
on the minimal congruent quotients of Corollary B.10.13.
