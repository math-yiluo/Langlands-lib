# Following a bounded induction column

`initialBounded` proves [InitialBoundedStatement](InitialBounded.md), the
bounded form of the preceding derivative and exponent-zero comparisons for
AGIKMS, Lemma 7.2.2(2), p. 123. The two implications use separation in the
family of the chosen occurrence. The occurrence as a member of its own
family (`JacquetTable.selfInFamily`), the transfer of reducedness to the
family (`JacquetTable.reducedInFamily`) and the full derivative criterion
(`JacquetTable.fullCriterion`) come from the module
`Langlands.Endoscopy.CoTempered.InitialFamilyLinesProof`.

## Positive exponent

For an induction adding a fixed multiset, `Within.power` proves the
restriction law for its $n$th power if the final weight is within the
bound. In the successor step a nonzero coefficient factors through an
intermediate label with two nonzero coefficients. Additivity and
nonnegativity put the previous parameter in range. Its description by
induction gives exactly the bound for applying the one-step law. The
restriction of the generator values composes because the intermediate
parameter still contains the original blocks.

Peel a pair while at least one copy of the block will remain. The removal
hypothesis supplies a smaller label with room for the pair. Since the old
parameter contains the support of the added pair, restriction, separation
and the multiplicity bound identify the entire induced column with the
specified singleton. Iteration retains both the exact power identity and
the parameter equality. For odd multiplicity, peel down to one copy.
The parameter equality puts the full power within the bound. Shortening
a pair cannot increase its weight, so the interior power also lies within
the bound. Forget the family restriction on the output labels of these
two comparisons and use `JacquetSpectrum.oddPrevious_of_restrict`. For
even multiplicity, peel down to two copies and use nonvanishing of the
first derivative there to construct `PreviousDerivative` directly.

## Exponent zero

The full induction satisfies `UnitaryLine`. Removal starts with a nonzero
retained column, so agreement transfers the lower bound and restriction
to the full operator. For repeated induction, a specified member of the
full column gives agreement in the other direction. Thus the retained
restriction and multiplicity bound imply the singleton equality by
separation. Apply `InitialZero.of_unitaryLine` within the family and
forget the family restriction on its output.

For a nonzero isolated retained column, `initialIsolated` on the full
operator gives the two summands, their opposite values and the exact
Jacquet image. Agreement identifies the column with the retained one,
and its restriction places every specified member back in the family.
These formulas, together with the retained removal and single-pair
rules, give `InitialSupported`.
