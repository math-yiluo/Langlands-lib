# Reading every root direction from a classical weight

`RootModel.EvenEntries` requires every occupied antidiagonal entry in
type D to have zero difference of level exponents. In all other types
this condition holds vacuously.

Let \(L\) be a standard classical Levi and \(S\) a real reductive
parabolic pair in the defining matrix realization. Assume
`RootModel L S` and `RootModel.SplitShape L S`. In type D assume also
that any antidiagonal position occurring in the real Lie algebra has
equal row and column exponents at the level of \(L\).

`RootModel.positive_direction` expresses each direction positive in
the base chamber as the normalized ray assigned to the restriction of
a positive absolute coroot. This restriction belongs to
`positiveWeights L`. For a `PinnedPath` and its simultaneous paths,
`PinnedPath.grading_onto` gives the conclusion up to sign for every
root direction and every nonzero field scale. The split centre may be
proper.

Choose a nonzero entry of a nonzero root vector. Evaluating the bracket
with the diagonal matrix of each split cocharacter shows that the
corresponding root evaluates as the difference \(f\) of the row and
column exponents. At the regular level \(l\), \(f(l)>0\). The
antidiagonal hypothesis rules out the exceptional type D position.
Standardness and `pair_test` applied to the reversed pair at \(-l\)
exclude the row index being larger than the column index.

For the ordered pair, `pair_test` supplies a positive coroot \(r\) such
that \(f\) and \(x\mapsto r\cdot x\) have the same strict positive set.
They have the same kernel by testing both signs. Applying this to
\((r\cdot l)y-(r\cdot y)l\) gives
\[
   (r\cdot l) f(y) = (r\cdot y) f(l).
\]
Both level values are positive. Dividing by them identifies the
normalized directions on all split cocharacters, which span by
`RootModel.spans`. Negating a direction outside the base chamber
gives the other orientation.

`RootModel.antidiagonal` supplies the extra type D condition for a
`FormLie` with unit coefficients, identity field involution, permutation
acting by reversal or fixation at each index, and opposite exponents
under that permutation at the level. In the reversal case the form
equation forces the antidiagonal entry to vanish. At a fixed index the
opposite-exponent condition forces exponent zero, as does reversal for
the paired index.
