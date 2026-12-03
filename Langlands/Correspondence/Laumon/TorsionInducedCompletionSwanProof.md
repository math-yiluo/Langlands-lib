# Swan induction for finite additive actions on curves

`torsionInducedCompletionSwan` proves `TorsionInducedCompletionSwanStatement` in
`Langlands.Henniart.Laumon`. It gives the degree-weighted cardinality Swan
conductor of the induced action at a closed point of the base as a sum over
the points of the cover above it. At each point of the cover the Swan term
appears with the correction \((\delta + 1 - e)\log |A|\), where \(\delta\) is
the different exponent, \(e\) is the ramification index and \(A\) is the
finite additive module.

The proof applies `torsionInducedCompletionSwanReduction` to
`coverPlaceDoubleCoset`, `coverCompletionInvariants` and
`coverCompletionUpperRamification`. The first identifies the Mackey factors
with the points above the chosen point. The second matches the local
ramification index, different exponent and residue degree with the curve
invariants. The third identifies the ramification subgroup images used to
count fixed elements in the local and curve Swan terms.

This is the local induction calculation in Raynaud, *Caractéristique
d’Euler-Poincaré d’un faisceau et cohomologie des variétés abéliennes*
(1965), §4, Lemme 1, pp. 133–134, with residue degrees retained over the
finite ground field. See also Serre, *Local Fields* (1979), VI §2,
Proposition 4 and its corollary, pp. 101–102.
