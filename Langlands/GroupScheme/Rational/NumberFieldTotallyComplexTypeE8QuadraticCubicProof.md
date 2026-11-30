# Cocycle vanishing for quasi-split E₈ on covers of degree two or three

`numberFieldTotallyComplexTypeE8QuadraticCubic` proves
`NumberFieldTotallyComplexTypeE8QuadraticCubicStatement` (module
`NumberFieldTotallyComplexTypeE8TowerInputs`) in every universe. Let `K` be a totally complex
number field and `G` an affine, locally finite-type group scheme over `Spec K`. Assume `G` is
simply connected, absolutely almost simple and quasi-split, with a Tits index whose vertices
are numbered by `Fin 8` with Cartan matrix `CartanMatrix.E 8`. Then every cocycle of `G` on a
finite Galois field cover `Spec L → Spec K` of degree `2` or `3` is trivial.

## Proof

The statement is a special case of `NumberFieldTotallyComplexQuasiSplitTypeE8Statement`
(module `NumberFieldTypeE8TotallyComplexInputs`), which has the same hypotheses but no degree
condition on the cover. The proof applies
`numberFieldTotallyComplexQuasiSplitTypeE8` (module `NumberFieldTotallyComplexQuasiSplitTypeE8Proof`)
to the given data and ignores the degree hypothesis.

## Mathematical origin

This is the case `p = 2, 3` of the cyclic step in the proof of Theorem 6.29 for type E₈ in
V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed
pp. 378–382 (PDF pp. 388–392). The Lean proof obtains it from vanishing on all finite Galois
covers, not from the cyclic argument directly.
