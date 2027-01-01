# Normalized operators for a single mixed block

`mixedNormalizedSingle` proves `MixedNormalizedSingleStatement` from
`Langlands.Endoscopy.CoTempered.MixedNormalized`. It gives the normalized
side of the comparison for one block in the proof of AGIKMS Proposition
4.5.2 (arXiv 2410.13504v3, p. 96).

The proof applies `mixedNormalizedSingleReduction` to `mixedHatTrace`.
The latter supplies a twisting endomorphism \(M\) of the normalized
induction with exponents \(-1/2,1/2\). Its twisted distribution is the sum
of those of the Arthur actions \(S\) on the diagonal constituent and \(A\)
on the swapped constituent.

For the given extension with inclusion \(j\) and projection \(q\), the
reduction uses inequivalence of the two irreducible constituents to show
that \(M\) preserves the image of \(j\). Schur's lemma makes the induced
operators scalar multiples of \(S\) and \(A\). Additivity of twisted
distributions and linear independence of the two twisted characters force
both scalars to be one. Thus \(M j = j S\) and \(q M = A q\).

Deleting the unique index in `Fin 1` leaves both normalizing products
empty. The constant families with values \(M\) and \(S\) are regular,
and the two identities give the required compatibilities in
`MixedOperators.Normalized`.
