# Positive trace ratios for a common family of local models

`KPTraceCoverData.HasPositiveEllipticComparisons` strengthens the common
elliptic comparisons of `KPFixedCentreCommonElliptic`. Fix a finite set of
places containing a supercuspidal place $a$ and prescribe local targets
with compatible central character. There is to be one family of copies of
discrete subspaces with the specified central action, lifting outside the
finite set, with one choice of local isotypic models and Haar measures.
For each $b\ne a$ with essentially square-integrable ordinary component and
the required determinant power transfers away from $a,b$, a test over
regular elliptic powers detects the target at $b$. Every such detecting test
has `HasKPPositiveFibre`. In particular the sum of traces over the copies
matching at all places in the set other than $b$ is a positive real multiple
of the target trace there. This allows repetitions and includes full matches.

`positiveEllipticTypeComparison` proves this last comparison on a given
family under a positive scalar product identity, a positive selecting pair at
$a$, power comparison tests, and the indicated representation and transfer
hypotheses. The underlying type comparison and detection follow from
`ellipticTypeComparison`. For the stronger assertion, the inverse coefficient
selects only the prescribed type at $a$. Use `kpPositiveTrace_of_characterLift`
on the star pullback at $b$, and `HasKPDetPowerTransfer.positiveFreeTrace` at
the free places. The common central action restricts to the same local scalar
character for all the copies at each place. These facts give the hypotheses
of `HasKPTypeComparison.positiveFibre`.

`positiveEllipticComparisons` constructs the family for a complete orthogonal
family in the discrete part with nonzero finite invariant quotient measure,
under the matched source powers, central character, unramified data outside
the set, completion identifications, local target and supercuspidality
hypotheses of the theorem. As in `commonEllipticComparisons`, choose central
measures admitting the power comparison tests. Use `positiveSectorComparison`
to choose the models and multiplicities before choosing $b$. Repeat the
models according to those multiplicities. The ordinary and covered traces
at $a$ are both positive by `IsKPCharacterLiftWithCentre.positiveSelectingComparison`.
Applying the first theorem now gives the required property. The conclusion
alone does not assert that any copy matches at every place.
