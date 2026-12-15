# Detecting pairs with regular support

`AuxiliaryRegularPlace.RegularAt` records that the entries of a detecting pair above the selected split place force `HasSplitRegularSupport` for any two families extending them. Only the two CM components and the unitary component there are prescribed.

`AuxiliaryRegularPlace.exists_regularAt` assumes an irreducible admissible local component and an occurrence of its split transfer in the real-base action. The intertwining equivalence for `IsSplitLocalTransfer` transports the occurrence to the matrix chart. Surjectivity preserves nonvanishing of the intertwiner. Using the canonical p-adic topology, the chart transfers the separation, countability, local compactness and total disconnectedness properties needed for `splitDetectingPair`.

## Origin

The construction combines `AuxiliaryRegularPlace.nonempty_tests` with `RealBaseAction.splitDetectingPair`. The character condition supplies detection, and `hasSplitRegularSupport_of_matrixTests` proves the support assertion for every extension.
