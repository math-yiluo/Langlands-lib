# Inversion on the inner Levi rows

Arthur, *A stable trace formula I*, p. 144, applies (6.6) in the spectral
version of (10.9). He interchanges summation and integration using the
twist property and the measures of §7. The coefficient then has the
form of (7.7) after restriction to the indicated stable supports at the
proper Levis. The last step for a quasisplit source compares with the
ordinary expansion, as on p. 136.

`OrbitRows` fixes inducing families, one Levi, and orbit measures on
representation labels and on the stable labels of each of finitely many
data. Write \(I(\pi)\) for the supplied value and \(b_j(\phi)\) for the
stable coefficient. `rows` uses the transfer row
\(\sum_\pi\Delta_j(\phi,\pi)I(\pi)\) as its value. `coefficient` forms
the sum over \(j\) with the given weights of the columns
\(\sum_\phi b_j(\phi)\Delta_j(\phi,\pi)\). `term` integrates the product
of this coefficient with \(I\) on the representation side.

`Estimate` requires the conditions of `OrbitMeasure.Transfer.Estimate`
for each datum, including summability of the integrated absolute entries.
The transfer matrices already require the simultaneous twist support,
injectivity and factor identities almost everywhere along the branches.
`Estimate.absolute` and `Estimate.integrable` give the two integrability
conclusions. `Estimate.inversion` applies `OrbitMeasure.integral_weighted`
to show that the weighted sum of the stable row integrals equals `term`.

`Restriction` gives a measurable embedding of an ordinary label space.
Its measure pushes forward to the restriction of the representation
measure to the image. The column coefficient must vanish off the image
and agree there with the given ordinary coefficient. On the image the
values must also agree. `Restriction.term_eq` restricts the integral
and changes variables. `UnitaryTuple.Identification` specializes these
comparisons to the spectral measures, `spectralCoefficient` and
`invariantCharacter` of the actual component expansions. Its `weighted`
lemma reindexes by all pairs of a component and a proper Levi, preserving
the Weyl ratios, to recover `UnitaryTuple.weighted`.

The construction computes the two transforms on supplied labels. It
assumes the orbit estimates and, for the ordinary comparison, the
specified termwise identifications. It does not establish the arithmetic
coefficient identities, the relevance and inversion theorem for weighted
characters, or the identification of the extended spectra and measures.
