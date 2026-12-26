# Assembling the standard unitary diagonals

`unitaryStandardTorus` proves `UnitaryStandardTorusStatement`, the single torus for the induced and Asai blocks in the unitary case of AGIKMS v3, Appendix A.6, Lemma A.6.1. It combines `unitaryResidualTorus`, `unitaryLeviTorus` and `unitaryBlockGeometry`.

Apply `unitaryResidualTorus` to the representative at zero from the tempered Levi hypothesis. Insert its values into the middle interval in `unitaryLeviTorus`. This gives the desired central scalar and both diagonals on each general linear interval.

By the partition into initial, middle and reversed intervals, a standard weight is either zero or the weight of an initial interval up to sign (`UnitaryBlocks.standard_cases`). Reversal negates the weight, giving an equivalence of the opposite position sets (`UnitaryBlocks.fiberRev`). Compose this equivalence with the initial position bijection from `unitaryBlockGeometry` to handle a negative weight. At zero use the middle position bijection. In each case composition of the indexing equivalences preserves the triangularization.

Reversal on the middle interval commutes with its inclusion, by the formula for its starting position and size (`UnitaryBlocks.middle_rev`). This shows that the reversed inverse values for the conjugate and the quotients at the square agree with the global torus formulas. In the outside case anti-invariance follows on the initial and middle intervals from the two torus constructions and on the reversed intervals by involutivity.
