# Computing the binary position at the marking shift

`CrystalPeriod.markingPosition` proves `MarkingPositionStatement`. The
coordinates are those of the given integral tuple frame `B`. Only the
period basis used to compute ranks is chosen in the proof.

The helper `positionAtShift` follows the rank argument of
`TupleFrame.signaturePosition` with the shift $s$ supplied. It assumes
that geometric reduction after $s$ arithmetic Frobenius steps equals Witt
reduction on the coefficient integers. `MatrixBounds.twist_iterate` and
`MatrixBounds.position` give a binary position at the $s$-th twist of
`B.point`. By `BinaryPosition.rank`, its counts are the ranks of the
reduced scaled inverse there.

To compute these ranks, reduce the reference lattice at shifts $s$ and
$s+1$. Both images span. The first reduction acts on scalars by Witt
reduction, the second by Witt reduction composed with `integerFrob`.
`ReferenceGenerator.shifted_phi` relates the two reductions by right
multiplication by the reduced scaled inverse. The left order action is
unchanged by the first shift. These facts give the hypotheses of
`TupleFrame.multiplier_rank`, which identifies the ranks with the Harris
signature via the tangent determinant condition.

For the trait tuple, the scalar algebra is `crystal.ι.toAlgebra`.
`crystal.fixed` gives descent, and `periodInteger_iff` applied to
`crystal.scalars` identifies the integral scalars. `exists_traitReduction`
gives the compatible geometric residue map. The scalar hypothesis for
`positionAtShift` is then precisely `markingShift_spec`. The basis from
`VirtualTwist.exists_periodBasis` for the primitive finite source satisfies
the required equation after `traitVirtualTwist_frobenius` identifies the
endomorphism and `traitCMTriple_period` identifies the extension degree
with the geometric period. This last rewrite is only in the basis equation,
so the frame and its point stay over `T.extension` throughout.
