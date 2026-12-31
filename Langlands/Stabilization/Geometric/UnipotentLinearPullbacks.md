# Linear pullbacks of the original tests

Arthur, *A stable trace formula I*, §1, pp. 17–21, §4, p. 64 and §10,
pp. 139–140, compares stable evaluations of restrictions and transfers.
This module gives a linear reduction for the original places in such a
comparison. It applies to a fixed pair of presentations of a common block.

`OriginalTest.LinearFamily` requires one presentation of the label and
one complex linear map into its test space, valid for the entire family.
Moving the place set along an equality preserves this property. Pulling
the tests into a fixed presentation composes the map with the test map
of the change of tensors. Evaluating the presentation equality at zero
identifies the chosen presentation even if the generating set is empty.

`original_linear` uses the original test of an enlargement. For the
distinguished product the input map is the linear restriction to the
Levi. For a flag it is the composite of the transfer with restriction
in the auxiliary group. `distinguished_linear` and `flag_linear` include
the transports of the place sets in these two constructions.

`Common.difference` subtracts the left pullback from the right in the
common original test space. The index equality for the right pullback
and the two fixed presentation identifications make this a linear map.
`null_of_generators` takes the inverse image of the stably null subspace
under that map and proves it contains a spanning set.

`null_of_comparisons` allows a separate spanning set for each regular
stable class in a specified set. For each class one takes the inverse
image of the span of measured comparisons. The comparison theorem for
the Haar family then gives stable nullity, using the supplied approximation
charts for omitted classes. This step requires a regular normalization
realized by the chosen Haar family on the lifts, unitarity, and the indicated
comparison memberships. It does not establish those local comparisons.
