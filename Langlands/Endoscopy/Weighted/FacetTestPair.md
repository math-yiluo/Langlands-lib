# Common hyperspecial tests in aligned coordinates

This is the specialization of the normalizer comparison of `FacetInitial`
and the common reduction of `FacetModel` to the two hyperspecial tests
in the introduction to Waldspurger, *Changement de caractéristique et
intégrales orbitales pondérées*. The identity corrections come from
retaining the pinned torus in the descent of §§1.1–1.5. The use of the
split origin and its finite grade follows the model of Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.1–2.3.

For arbitrary pinned data with identity conjugators, the hypotheses of
`PinnedData.matched_of_one` include compatibility with a common finite
unramified action, compatibility of the tame frames with the same
residue quotient, and a bijection of the simple supports preserving
root indices. Both correction products have empty word and torus factor
one. Their characters have the same graded term since the degree-zero
power is one and reduction sends one to one, as seen after the injective
residue field inclusion. `PinnedData.weight_of_one` inserts this product
in the weight formula on a lift of each tame operator. The empty word
acts trivially and the character action is the finite quotient action.

`TestPinning.matched` and `TestPinning.weight` specialize these lemmas
to primitive pinnings. The simple supports may require prior alignment.
With the good-prime and rank bounds, `TestPinning.paired` uses
`PinnedInitialStatement` to choose the expansions and one transport.
The first integral model and its `TestLatticeStatement` suffice to
show that all shifts vanish, so zero satisfies the position equations.

`TestPinning.RealizesTest` requires a special base with the given model,
its integral subgroup as the compact, and equality of the inflated
constant one with the indicator of its Lie lattice. For any full
reduction, `TestPinning.realizesTest` proves this from the three
comparisons of `FacetHyperspecial` by composing the two subgroup
membership tests and using `test_indicator`.

`TestPinning.common` works with any expansions from the same words
realizing one transport. It assumes the bounds and both integral models,
their three comparisons, `DescentStatement` on each side and
`CommonModelStatement`. Descent supplies both sets of coordinates and
finiteness of the zero grade. The words give the common normalization.
Both full reductions in the common model therefore realize the tests.
All root values at zero have denominator one, and the special position
on the first side supplies the maximal split torus. The common grading
thus has both nilpotent support properties and the split comparison.
