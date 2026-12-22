# Weights and the new place in the flag sums

The two lemmas supply the counting and integral laws in `FlagOrbits`.
They specialize the argument of J. Arthur, *A stable trace formula I.
General expansions*, §10, pp. 139–140, to an enlargement by one place.

## Multiplicities

Fix a product orbit $b$ and an orbit $g$ of extensions. `FibreLabels`
specifies the labels at this pair, with a common set of copies for the
transported product labels. The flags are indexed, for each copy, by the
left orbit labels of a `LeviPairOrbit` $X$. Their individual weight is
$X.\mathrm{leftWeight}$. The product labels are indexed by the Levi orbit
in the inner form times the relative orbit on the Levi datum. Their weight
is the inner Weyl ratio times the Levi coefficient. The factor
$\iota_b(g)$ groups the extension orbit, so it is the size of this orbit
times the individual extension coefficient. The label equivalences,
relative Weyl group isomorphism and the individual normalizations are
inputs.

`counts_of_labels` applies `LeviRearrangementStatement` (STF I, Lemma 10.2).
A constant weight sums to the cardinality of its fibre times its value.
The relative Weyl group isomorphism identifies the products of Levi orbit
size and Weyl ratio for the inner form and its counterpart. The left and
right weight identity then gives `Counts`, with the same factor for the
copies on each side.

## Integral at the extra place

`AtPlace` fixes a model of `UnramifiedLeviSplitting` and a place $v$ whose
image under its place embedding is the new finite place $q$. It identifies
the transferred weighted orbital integral at the chosen element with the
product representative's integral, and the endoscopic expression with the
weighted sum of the stable integrals at the flag representatives. It
requires `SingleInputs` at $v$, including the regular fundamental lemma
for an unramified datum, the ramified vanishing and twist inputs, and the
germ reduction. Under `UnramifiedLeviSingleStatement` (STF I, §8, p. 107),
`integralLaw_of_single` compares the two expressions at that element.
This uses the local hypotheses at $q$ only. These hypotheses must be
supplied wherever the lemma is applied, including for auxiliary groups.
