# Constructing the product family and transferring each cycle

`orderedCycles` proves `OrderedCyclesStatement`. It supplies the product
character and the single-cycle transfers used in the ordered Levi
comparison of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets* (arXiv:2410.13504v3,
§1.10 and the proof of Lemma 6.3.1). The trace normalization in
`OrderedCycles.Equation` is an input to the second assertion.

## Occurrences and characters

For a tuple $a$ of occurrences, let $\rho_j$ be the given model of the
label at $a_j$. Admissible Schur gives scalar endomorphisms of every
$\rho_j$. Thus `FiniteTensor.isIrreducible_external` applies, and
`FiniteTensor.isAdmissible_external` supplies admissibility. Both properties
pass to the representation pulled back along the topological group
isomorphism $\beta$. Take its smooth irreducible class. The representative
selected by the class is equivalent to the pullback, so it too is
admissible. This gives the required label on $H$. Keeping all tuples as
occurrences and multiplying their weights proves `exists_product`.

For any realization of these models, `theta_product` first uses equivalence
invariance of the distribution character. The transformation formula for
twisted distributions with identity operator transports the pulled-back
character to the product. The two test-function pullbacks cancel, and the
pushforward of Haar measure is the specified product measure. The formula
`BaseChange.distribution_external_piTensor` now gives the product of the
individual characters. Expanding the finite product of weighted sums and
reindexing by the occurrence equivalence proves `stable_product`. This
argument includes repeated labels and the empty index type.

## Descent and normalization

The new `OrderedNormalization.Data` copies the unpaired realizations, the
twists $\theta$, the standard sources, the Levi factors, the involutivity,
the lift formula and the ordered cuts of `OrderedCycles.Data`. For each
component it keeps the residual chart with its grid span and local
solutions. Given a descent of the twists, a signed Weyl element and
compatible cycles, it takes the `Row` that the original chart supplies for
these cycles; this row does not depend on the descent.

The cycle blocks of `LeviCycles.Blocks` reuse the cycle coordinates and
the groups, orbit data and coordinates of the row. On cycle $j$ apply the
second conclusion of `orderedSingle`, the proof of `OrderedSingleStatement`
in the imported module `OrderedSingleProof`, to the descent, at the position of the
first entry of the cycle and with its total flip `c.sign j`; the hypothesis
`OrderedSingle.Geometry` is the field `Row.geometry`. This gives
`HasSingleTransfer` for the cycle. For continuity of the wrap map,
`continuous_wrap` embeds a group element as a constant tuple, applies the
cycle action in the given coordinates and evaluates the last coordinate.
The wrap equation contained in `HasSingleTransfer` identifies this
continuous composite with the wrap map.

The product family of `exists_product` for the target families of the row
gives the stable distribution of the blocks. Its tensor identity is
`stable_product`. Apply the row equation to this very family. The
equality of the descended twists with $\theta$, the first part of
`PacketTable.GeneralLinear.Descends`, turns the coordinate formula of
`OrderedProduct.Reads` into the formula required by
`OrderedCycles.Equation`. The two slice conditions and the two orbital
tests are exactly those of the equation. This yields
`OrderedNormalization.Identity` with the same Levi factors, residual cuts,
twists and standard sources.
