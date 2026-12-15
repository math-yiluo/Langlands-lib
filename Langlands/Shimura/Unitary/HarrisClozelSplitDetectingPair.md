# Detecting pairs at split places

`RealBaseAction.splitDetectingPair` uses a chart of one CM place above a split finite place. Suppose an irreducible admissible representation in the chart occurs there and its character is nonzero on the convolution of two Schwartz–Bruhat functions. Then the two functions give a detecting pair with division and unitary entries `splitDivisionFunctions` and `splitUnitaryFunction`.

For the identity chart, `exists_detectingPair_first` keeps the first test unchanged. `exists_detectingPair_selection` thus realizes the first entry of `DivisionSelectionTests` when the occurring representation is the division transfer of a supercuspidal representation.

`nonempty_detectingPair_split` works for any irreducible admissible occurrence at one of the two places. `nonempty_detectingPair` combines it with the nonsplit result under twisted trace nonvanishing and quasi-splitness in the nonsplit case.

## Origin and proof

Choose the geometric measures using `exists_split_matching_measures`. By `cyclicExternalTensorTrace`, the twisted trace of the tensor product against exchange is the character of the convolution. Hence `splitFactor_detectsProduct` proves detection. The first entry in the identity chart follows from `splitDivisionFunctions_apply`. For selection apply `divisionSelectionTests_nonempty`. In the general split case, take a test of nonzero character from `CharacterSeparation.exists_distribution_ne_zero` and use the normalized indicator of a compact open subgroup of right invariance as the second test. Their convolution equals the first test. The nonsplit branch uses `nonempty_detectingPair_nonsplit`.
