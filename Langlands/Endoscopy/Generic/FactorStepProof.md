# The generic character sum away from the identity

`factorStep` proves [FactorStepStatement](FactorStep.md) for a tempered
key with more than one connected packet member. Fix the source Whittaker
datum $(U,\chi)$ and let $\rho_i$ denote the component representation
of member $i$ at this datum. By `component`, injectivity of the pairing
and the packet size hypothesis reduce `GenericAt` to equation (†) of
AGIKMS, Appendix D.3. For every component element $v\ne 1$ we need

$$
  \sum_i \mathbf 1_{\operatorname{Hom}_U(\pi_i,\chi)\ne 0}
    \operatorname{tr}\rho_i(v)=1.
$$

## Choosing the split

Use the component equivalence to write $v$ as the image of a nonzero
additive class. By `connectedDistribution`, a connected sign represents
its image in the full quotient, and this image is nonzero. Take the
transfer and ordered split supplied for that sign. The first part of
`classicalComparison` supplies admissibility and irreducibility of the
external products, so we can form the two connected factors and use
`TableFactorInputs` for this choice.

The table's twist identities allow `splitDescent` to carry temperedness
to both sides and to set all three Arthur signs to zero. On each side
`transportUnit` uses the parameter equality and the table presentation
to apply the given `AllUnit` implication. It also identifies the full
packet at the distinguished datum with the transported table packet.
Thus the endoscopic datum agrees with the one in `ProductECR`, and
`ProductECR.tensorRelation` gives the identity at every tensor sum length.

## Comparing the distributions

Realize the three charts by `tableCoordinates`. Apply `factorCalibration`
with the calibration on these coordinates, the source functional bound
and the two individual bounds contained in `AllUnit`. This gives a
comparison for `splitValue`.

For a matching pair of tests, `Comparison.realize` gives a connected
source test and a matching sum of $n$ tensors with a common expansion
for all product characters. Apply `splitTrace` using the tensor relation
at this $n$ and the three vanishing Arthur signs. The expansion evaluates
the unweighted sum of the product characters. The source trace identity
identifies the weights on the other side with $\operatorname{tr}\rho_i(v)$.
The equality uses matching of the whole sum, without assuming separate
matching preimages for its terms.

For each regular index, `productMultiplicity` gives a unique generic
product member for the corresponding pair of Whittaker data. This member
can depend on the index. Since the stable weights in the preceding
equality are all one, `splitValue` uses the constant label $1$ on the
one-element type `Unit` in `regularTest`. This supplies the required
identity value without any pairing hypothesis away from the identity
on either factor. The normalized test now gives (†), so `component`
yields the unique generic source member with trace identically one.
