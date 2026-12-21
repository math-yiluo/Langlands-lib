# Local normalization on the paired graph at bounded rank

`not_dvd_parameterModulus` first applies `padicComparison` to convert
equality of the local lattices into nondivisibility of their two indices.
The two instances of `WaldspurgerGood.groupGoodAt` exclude the prime from
both Weyl orders. Since the prime is odd, this accounts for every factor
of `parameterModulus`. In particular the proof requires no estimate of
either lattice index.

`rankUniformTransfer` uses `ComparisonFields.nonempty_iff` and constructs
the labellings for any such fields. `parameterPrime` supplies the units.
In each field `LabellingInputs.paired` gives a `PairedLabelling`, which
labels both graphs on the tame grading; its `transport` is the regular
equivalence of that field. The toral map on the common graded
coefficients gives the simultaneous matches via `PairedLabelling.matching`.
Apply `pairedLocalMeasures` in each field to choose four systems of
reduction measures paired along the two entire graphs.

## Changing measures within a field

`StableLieFamily.regularTower_withMeasures` compares a toral chart for
the original measures with an arbitrary chart witnessing reduction
measures on the same family at the same parameter. The two standardized
families agree by definition, since standardization replaces the original
measures. Using a match of the parameter with itself, `regularTower_eq`
identifies the two reduction values. The second is the actual stable
value with the chosen reduction measures by `isReductionValue_iff`.

`PairedLabelling.rescaling` obtains both self-matches from the label
graphs by reflexivity. At an integral parameter with paired measures,
`PairedPoint.normalization` expresses the two original stable values
as the same positive inverse scalar times the two reduction values of
the witnessing charts. The preceding comparison replaces those reduction
values by the stable values for the chosen systems. If the original
measures are unpaired at an integral parameter, there is no equation to
check and the function may be set to one. At a nonintegral parameter
its image is nonintegral too. All four local values vanish by `stable_zero`
and `ToralIntegral.toralIntegralStatement`, so one again suffices.
Choosing these scalars as a function gives `PairedRescaling`.

## Comparing fields

For unramified families on the prescribed diagrams, changing the measures
preserves unramifiedness. Apply `StableLieFamily.reduced_eq` twice, using
the ordinary kernel and toral integrality theorems and the respective
weighted facet hypotheses. Integrality on the first match follows from
integrality along the two graphs and on the second match. This proves
the final simultaneous equality of reduced values.

`PairedRescaling.compare` is a further consequence for the original
measures. Given the two reduced equalities at \(b,b'\) and paired measures
at each integral argument in question, write \(a(b)\) and \(a'(b')\)
for the two rescaling factors. The common multiplier from the first field
to the second is \(a'(b')/a(b)\). The proof uses positivity to cancel
the denominator, even when a stable value is zero.

`PairedRescaling.transfer` uses this calculation for every matching pair.
The common multiplier cancels across the coefficient in the regular
identity. Given the identity over the first field, lift each parameter
over the second back to the first and apply the pointwise equivalence.
The other direction uses lifts from the first to the second. This step
places no further conditions on the residue prime.
