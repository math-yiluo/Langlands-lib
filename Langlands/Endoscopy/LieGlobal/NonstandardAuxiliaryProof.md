# Passing from the uniform local theorem to almost all completions

`nonstandardAuxiliaryUnit` proves
[`NonstandardAuxiliaryUnitStatement`](NonstandardAuxiliary.md). Its sole
premise is `NonstandardUnitStatement`, the uniform local form of the
comparison in Waldspurger, *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales* (15 May 2006), §4.10, p. 52. The finite set plays
the role of the one in condition (lf) of *Le lemme fondamental implique
le transfert* (1997), §§1.4 and 10.4, pp. 156 and 216.

`completionResiduePrime` composes `FiniteCompletion.canonicalResidueEquiv`
with the inverse of `CompletionResidue.adicResidueEquiv`. It transports the
characteristic of the global residue field to that of the local field and
then uses `residueCharacteristic_eq_residuePrime`.

Fix the rank before obtaining the local bound. Insert the distinguished
place among the bad places, adjoin the reciprocal scales, and apply
`Weighted.uniformFiniteException` with the larger of the local and supplied
bounds. No local degree condition is needed. The resulting set has the
required inclusions, and its complement satisfies both bounds and the
completed-integer unit property. The exact description of the excluded
primes also rules out divisibility of each numerator and denominator.
Indeed a prime dividing either nonzero integer would belong to its finite
prime support. This gives `RatPrimeUnit` in the local residue characteristic.

For any triple in the stated range the root condition `T.roots` already
gives positivity. Apply the local theorem with these scale certificates.
The integral models, measures, tests, centralizer families and orbit
parameters retain exactly their local quantifiers.
