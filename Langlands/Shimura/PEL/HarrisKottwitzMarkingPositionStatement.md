# The Harris signature at the prescribed marking shift

`CrystalPeriod.MarkingPositionStatement` concerns a tuple fixed by the trait
correspondence at a positive iterate $m$. The place is the Harris place and
the unramified chart and hyperspecial level have the same subgroup. The
reference virtual datum has period $e_0m$, where $e_0$ is the Frobenius
exponent of the closed residue field. Its `CrystalComparison` uses
`fixedPointDieudonne v` and the extension of the test datum `T`.

For **every** `TupleFrame` of `traitTuple t` with endomorphism
`t.traitFrobenius` over this extension, using the coefficient embedding
`crystal.ι`, the statement gives a binary position at the twist of its
point by exactly `markingShift c T hv Z₀ (fixedPointDieudonne v) crystal`.
The counts at all complex embeddings of the CM field are the values of
`C.hodgeFunction`. Thus one can apply the statement to a frame already
carrying a pairing identity and retain the same integral coordinates.
Frame existence and the pairing identity are separate from this statement.

This internal refinement of `TupleFrame.signaturePosition` uses the residue
identity of `markingShift_spec` to prescribe the shift. The test exponent
uses the quotient by the reflex degree as in `traitCMTriple_period`. That
identity relates the degree of `T.extension` to the period of the geometric
fixed tuple.
