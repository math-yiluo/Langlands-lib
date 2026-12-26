# The original Levi trace and the ordered parabolic

`orderedNormalization` proves `OrderedNormalizationStatement`. It uses
the paired trace identity of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §1.10, pp. 30–31, in the form of the hypothesis
`OrderedNormalization.Identity`. All references to the extension in
this argument are to the operators of the given presentation.

## Products of ordinary characters

For two admissible representations, `PairedExtension.twisted_tensor`
with both endomorphisms equal to the identity evaluates the character of
the external tensor representation on a pure tensor of tests. The tensor
of the two identity endomorphisms acts as the identity on pure tensors
of vectors, hence on the representation. `twistedDistribution_one`
removes the twists. Every test is a finite sum of pure tensors by
`SchwartzBruhat.exists_tensor_expansion`, so equality on these tests
gives equality of distributions.

Apply this argument to the two residual groups and then to the first
group and their product with its product Haar measure. Distributing the
tensor over each of the three weighted sums gives `full_eq`. For a
residual packet the coefficient of each character in `ofPacket` absorbs
the inverse subgroup index. Taking this scalar back outside the sum gives
`LeviIndex.pointStable`.

## Matching and the original extension

`orderedConjugation` proves that the coordinate change reads the given
lift as the cycle twist and preserves the group law and Haar measure.
For a pair of unshifted matching tests `orderedRational` supplies
families of representatives on their slices. At each rational row take
the raw sums as GL test functions. The matching equivalence in the same
result identifies their cycle sums with the required index correction.
These are the hypotheses of the original trace identity. Apply it, then
use `full_eq` and the two residual index calculations to identify the
answer with `LeviIndex.pointTarget`.

## Constructing the ordered data

Take the canonical local field structure on the common ground field. As
an algebra over the `p`-adic numbers it has characteristic zero, which
`orderedChart` and `orderedRational` require. The product chart, local solutions and grid span give residual geometry
by `orderedChart`. At each descent, its equality of twists transports
the signed lift and involution laws. Choose signed cycle coordinates by
`orderedConjugation` and take the supplied blocks for this decomposition.
Use the first conclusion of `orderedProduct` to choose the coordinate
map. Its second conclusion applies the unshifted trace formula just
proved to obtain the orbital data with the reflection shift determined
by the residual component. Together with the given unpaired data and
standard sources this constructs `OrderedSwap.Parabolic`.
