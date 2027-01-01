# Fixed sections of the equal-parameter interchange

`HasNoFixedSection` requires that a section carried to itself by the specified
block transposition at zero be zero. The sections come from data of the given
shape with one common cuspidal class trivial on the split centre. The image
relation is `HasSlotExpansion`, so this condition concerns the continued
intertwining operator.

`HasNoFixedSection.sign` derives `HasOriginSign` from this condition. It is an
application of the elementary involution argument to the imaginary-parameter
intertwining identities. In particular it gives a way to prove the sign when
a computation can exclude the eigenvalue $+1$ without first determining the
normalizing constants. The exclusion itself is a hypothesis.

## Addition of expansions

For two square-integrable induced forms, `intertwiningIntegrability` gives
a chamber of absolute convergence for each integral. Taking the greater of
the two thresholds, `operator_add` applies additivity of the integral to
the twisted forms. `HasSlotExpansion.add` then appends the two families
of coefficients and vectors and uses the larger of all the thresholds.
The common domain is the intersection over all individual coefficients,
so an empty family contributes the whole space. This proves both the
chamber identity and the required expansion for the sum at the given
imaginary parameter.

## Returning to the same space

Take a section $v$ and choose its image $u$ at zero by
`DatumGramContour.exists_slotImage`. The common class gives equality of
block ranks, so the transposition belongs to the Weyl support.
`HasSlotExpansion.permutedSection` puts $u$ in the permuted datum. After
identifying the ranks, `cuspidalOperatorMultiplicityOne` identifies the
realizations with those of the original datum. Thus both vectors belong to
`datumCoefficientSpace` for this datum, and so does their sum.

`DatumGramContour.IsSlotImage.inv` sends $u$ back to $v$, since the
permutation is its own inverse and preserves zero. Adding the two expansions
now gives a fixed section $v+u$. The hypothesis forces $v+u=0$, which
yields the expansion with output $-v$.
