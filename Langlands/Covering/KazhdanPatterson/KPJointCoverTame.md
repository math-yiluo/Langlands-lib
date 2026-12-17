# Ordered tame letters on the covering operator

For each place outside the selected set, `KPTraceCoverData.jointTameHaar` uses the Haar measure in the topology of the normalized tame splitting. `jointTameTest` inserts an ordered list of standard test letters in the finite factors using `jointStandardWord`. `jointTameOperator` applies the corresponding `kpDiscreteWordOperator` on the automorphic quotient with these same measures, splittings and uniformizers. Each letter carries its own choice of adjoint.

`jointTameTest_units` proves that simultaneous ordinary and covering insertion preserves `kpJointFiniteUnits`. Exclude the finite set of places in the list and use `kpJointWord_away`.

For finite matching data and continuous compactly supported full covering tests before and after insertion, `jointTameOperator_word` identifies left multiplication by `jointTameOperator` with the global split convolution after insertion. The twisted embedding factors through `traceLocalEquiv` and the local embedding, so its continuity follows from `traceLocalHomeomorph` and continuity of the local embedding. The operator formula now follows on each vector from `jointCoverOperator.word` and the defining split integral. The proof preserves the order of letters even when they occur at the same place.
