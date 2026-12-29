# Building the test on the product

`tensorRegular` applies `germDilation` on the source and on the tensor
expansion. The resulting scaled charts give expansions and the transfer
hypothesis supplies matching on them. `orbitalSeparation` proves linear
independence of the transformed regular distributions on the source.
The source coefficient is the Whittaker indicator by `ordinaryCoefficient`.
On the target `tensorCoefficient` gives the product Whittaker indicator at
every pair of regular indices. The coefficient array is determined by the
two germs, independently of the witness for the tensor expansion.
These facts and the supplied normalization data construct `RegularTest`.

The identity has the identity linear lift, which preserves the form and
the regular distributions. Pair each target symmetry with this identity
symmetry on the other factor in `tensorFiber`. Apply `germSymmetry` to
the source and to both resulting symmetries of the product. Evaluate each
compatibility on the chosen scaled charts.
