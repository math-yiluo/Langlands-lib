# Paired descent from matching of the fixer actions

`faceAverage_of_matching` is a conditional proof of `FaceAverageStatement`
for an arbitrary position. It combines the descent of the translated face
in Waldspurger, *Endoscopie et changement de caractéristique – intégrales
orbitales pondérées* (2009), §5.3, Lemme 5.1, pp. 1786–1791, with the
comparison of full fixers in `FacetPairedReduction`.

The proof uses `TameCommonModelStatement` at positions with tame root
values. The unrestricted comparison also assumes `NonTameImageStatement`
in each order of the two fields, which may live in different universes.
Only the branch with a root denominator divisible by the residue
characteristic uses these additional hypotheses. Together they give
`CommonReductionStatement` by `commonReduction_of_tameModel_nonTameImage`.

For the inner faces, `faceCells_of_reductions` uses this comparison
to produce common Levi compacts. Its other inputs include the double
coset decomposition, translated law, Levi fixer comparison, radical
measure formula, Levi mass comparison, height law and construction of
Levi bases. These remain hypotheses. The face comparison, nested
parabolics, Levi parabolics and restriction of transport and lattices
are supplied over each field by `faceLeviStatement`, `nestedParabolic`,
`leviParabolics`, `subsystemTransportStatement` and `subsystemLatticeStatement`.

Finally `faceAverage_of_cells` uses the resulting inner face decomposition,
the height law, the assumed splitting of the face and the two instances
of `faceLeviStatement`. Its induction on the Levi roots gives equality
of the mean tests, the same correction family for both fields and
preservation of admissibility when the original data are admissible.
