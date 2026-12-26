# Coefficient comparison for Hecke tests with a finite place

`heckeCoefficientComparison` applies `heckeCoefficientComparison_of`
to `centralCharacterConvention`, `regularOrbitTranslation` and the
theorem `unipotentCoefficientExtraction`. This specializes the
coefficient argument in Arthur, *A stable trace formula III. Proof of the
main theorems*, §9, pp. 129–131, to Hecke tests with a finite place in $S$.

The character convention makes the central translates independent of
the choice of representative. Compact support modulo the torus and the
stable cutoffs at the chosen finite place allow extraction on Hecke tests.
For each test, only finitely many central classes contribute to the
difference of the endoscopic and invariant forms. The translated invariant
distributions are linearly independent on admissible tests.
In the quasi-split case the reindexing of regular orbits and the assumed
normalization show that translation preserves stable nullity. Extraction
also gives pointwise finiteness for the stable sum. The stable span and
kernel properties then give independence of the translated endoscopic
distributions on stably null admissible tests after removing the stable
indices.

The two vanishing assumptions yield the two parts of the unipotent
comparison under `EllipticInputs`. The assembly lemma finally applies
`UnipotentComparison.ellipticComparison` with the stated descent
hypotheses and preservation of stable nullity.
