# Checking added coordinates by finite Hecke tests

The stable recursion of Arthur, *A stable trace formula I*, §8, (8.1)–(8.2),
pp. 104–106, uses a bounded parameter on the added places. This module gives
a test for identifying that parameter when two presentations of a stable
label admit pullbacks to a common presentation. It combines the row
injectivity of `UnipotentAddedRows` with `TensorChange.added_eq` in
`UnipotentTensorChange`.

For a presentation, `determine` tests an index $k$ against the projected
added index on a spanning family in the finite Hecke space. Both indices
range over the bounded extended endoscopic index type `I.Stable`. There is
no assumption that the projection belongs to `I.stableClasses`. The transfer
law writes both distributions as finite linear combinations of the
restricted orbital measures. Linear independence gives equality of their
transfer rows. The original index of the presentation provides the fixed
label needed for injectivity of the row map.

For `Common`, the two enlarged changes identify the same index in the
common block. `rightTensor` places the right tensor change at that index.
`ExtraTests` asks for a spanning family on the right, independence there,
and, for each test in that family, a test on the left with two properties.
The proposed index on the right must give the reference value on the left,
and the two lifted tests must agree under `I.stableOrbital d` for every
`d : I.Stable` at the added places of the common presentation. This includes
indices outside `I.stableClasses`. Equivalently, their difference must lie
in the intersection of the kernels of all these bounded extended endoscopic
orbital forms.
`ExtraTests.identify` uses both tensor changes to pass the comparison
through the common added index, then applies `determine`. `at_added`
transports any predicate along this equality.

`FlagEntry` applies the arithmetic test `AtAdded` to a variable index of a
flag presentation, transporting the predicate along the equality of the
original place sets. `flagEntry_added` proves that at the actual projected
index this recovers `ProjectedFlag` for both kinds of ambient datum.
The lifting and independence hypotheses of `ExtraTests` are inputs to this
criterion.
