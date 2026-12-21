# From the Jacquet comparison to the untwisted identity

`equalExponentReduction` proves `EqualExponentReductionStatement`. This is
a conditional proof. It uses `JacquetExistence`, `ChamberCoefficient` and
`EqualInversionShiftStatement` at the universes of the statement.

At zero, take Jacquet families for the inducing form and its transport
along `tensorReindex`. The latter satisfies the required character relation
by `permutedDual_mem`. The stable case of the chamber comparison evaluates
the second family on the normalized map and gives the first functional.

The private `jacquet_blocks` compares the two functionals after identifying
the blocks. Along the strictly decreasing direction with entries $-i$, take
the flat extension of a section and apply the induced block maps to obtain
another flat section. Their Jacquet integrands agree pointwise by agreement
of the inducing forms. Both integral formulas hold on an open neighborhood
of a sufficiently large real point. Analytic continuation gives equality
at zero. `jacquet_cast` allows the reordered blocks to live on their own
block shape. Agreement of the inducing forms follows from `LeviNormalized`
by surjectivity of `tensorReindex`.

Thus the endomorphism at zero fixes a nonzero functional. By
`TwistedGL.standardEndomorphism` it acts by a scalar, and evaluating at a
section on which the functional is nonzero forces that scalar to be one.

Finally, the equalities on inversions give existence at both parameters and
the comparison on flat extensions by the shift hypothesis. Both transport
of the reordered shape and induction of block isomorphisms act pointwise
in the compact picture, independently of the parameter. Injectivity of
compact restriction therefore transports the identity to the given shifts.
`IsNormalizedTo.unique` gives uniqueness with the named target.
