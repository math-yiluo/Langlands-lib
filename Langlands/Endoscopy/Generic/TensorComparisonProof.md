# Realizing a comparison on product charts

`tensorComparison` proves `TensorComparisonStatement`. It constructs a
`Comparison` from transfer for `averagedMatching D U V N` and the given
germ data. The target Whittaker lattices are supplied separately for the
positive and negative factors.

`tensorComparison` invokes `germDilation` on the source and on the given
tensor expansion. The resulting charts meet `Scaled`, so `TransfersTo`
supplies transfer on exactly those charts. On the source,
`ordinaryCoefficient` gives the indicator formula at the designated
index and `orbitalSeparation` gives independence after Fourier transform.

For each pair of regular indices, `tensorCoefficient` uses `AtOrbit` on
the two individual factors. Its formula applies to the given expansion
because the regular coefficient function of every `TensorExpansion.model`
is definitionally the product of the two coefficient functions. Thus the
indicator refers to functionals for the product subgroup and product
character. These formulas and the two expansions yield a `RegularTest`.

Using the two invariant fiber hypotheses, `tensorFiber` gives the product
symmetry for a pair of factor symmetries.
Pair each coordinate automorphism with the identity on the other factor.
`germSymmetry` turns these two symmetries and the source symmetry into
compatibility of the actual scaled charts. The second assertion of
`classicalComparison` now realizes the connected comparison over the
identity field equivalence.
