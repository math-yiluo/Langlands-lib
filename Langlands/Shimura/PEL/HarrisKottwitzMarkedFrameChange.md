# Changing the rational identification of a marked fixed point

Fix the rational virtual datum, its two local comparisons and a witness
that its polarization comes from a change of form on a virtual reference.
For two points with markings into this datum,
`MarkedFrame.orbitOf_eq_iff_similarity` characterizes equality of their
level orbits by a single rational self-similarity $d$. This is an
automorphism intertwining the virtual structures and preserving the
polarization up to a rational unit. Its inverse carries the first
transported tame level to the second. For the crystalline condition,
`integralAlong` tests a period covector on the integral crystal pulled
back by the composite of $d$ followed by the inverse first marking. The
result must agree, for every period vector, with `integralLocus` for the
second marking.

This is a consequence of the coordinate criterion `MarkedFrame.orbitOf_eq_iff`.
By `diagonalPoint_surjective` and `formSimilarity_iff_centralizerAut`, both
existential quantifiers can be expressed using rational points of the same
centralizer. For each such point, `diagonalPoint_away` and
`centralizerAut_inv_tate` identify the tame action. `diagonalPoint_atP`,
`norm_eq_testDatum_norm` and `FrobeniusEvaluation.crystal` identify the
action on periods. Contravariance of crystalline pullback gives the order
of the composite in `integralAlong`.

For two markings of the same point, take $d$ to be the inverse of the
second marking followed by the first. Cancellation gives `orbitOf_eq`.
Conversely, `nonempty_of_orbitOf_eq` composes the first marking with
$d^{-1}$ to put the first point in the precise pair of frames used for
the second. These conclusions concern the choice of marking. They leave
uniqueness of a point in given frames as a separate problem.
