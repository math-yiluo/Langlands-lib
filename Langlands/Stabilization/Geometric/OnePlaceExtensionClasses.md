# One-place extension classes for the identity comparison

The added finite place in the return to an archimedean level contributes
a transfer row and the extension sum of Arthur, *A stable trace formula I*,
§8, (8.1)–(8.2), pp. 104–106. The classification of the terms uses the
simultaneous conjugacy in *On the transfer of distributions. Weighted
orbital integrals*, (9.14), pp. 91–94, as in the global rearrangement of
STF I, Lemma 10.2. This module constructs `SourceGeometry.ExtensionClasses`
for the one-place model. The construction precedes restriction to indices
with nonzero coefficients.

## Matching stable entries

A `StableEntry` in an `UnramifiedLeviSystem` consists of a pair and a
stable class for that pair. A `Matching` relates entries with the same
status for the conjunction of quasi-splitness and unramifiedness. For
related entries satisfying this conjunction one compares the transferred
inputs in (8.1) and gives a bijection of the proper branches of the
trivial-datum recursion. Corresponding branches must have equal weights
and related target entries. Equality of the entries themselves is one
such matching.

`Matching.stable` proves equality of the stable functions by induction on
the dimension of the first pair. In the inactive case both functions
vanish. In the active case the transferred terms agree and reindexing the
finite sums reduces the comparison to the matched branches. Each branch
on the first side has strictly smaller dimension.

## From the model to the family

`SourceGeometry.OnePlace` takes the unramified system and its `LocalModel`
with singleton place set mapped to the given finite place. It specifies the
local element at each label, bijections on ordinary classes at the product
positions, and compatibility of normalized transfer factors and weighted
orbital integrals. The extensions in the system must be enumerated by the
matrix marks of `LeviExtensionOrbits` and their coefficients must be
normalized by `Coefficient.iLevi`. The finite actions, matrix orbit
representatives and their centre indices are inputs. The indices can in
particular be read from the global positions by `extensionIndices`.

`StableRows` compares the stable value of the marked representative with
the stable integral at each corresponding flag. It requires the input
matching above for transport by the matrix automorphisms of the Levi mark.
Given an arbitrary extension, the class bijection gives its position in
the list for its representative. The orbit theorem puts that position in
the marked orbit. Surjectivity from the matrix stabilizer supplies a lift,
so `Matching.stable` reduces the value at the extension to the comparison
at the representative. `StableRows.classes` combines this calculation
with the classification, list identifications and centre ratios of
`LeviExtensionOrbits`.

`IdentityFamily.classes_of_onePlace` applies this construction together
with `classes_of_transfers`. One needs proper transfer matching at the
original identity cases. For each such case, on a cofinite set of finite
places where the case and its direct auxiliaries are ready, one needs a
common source geometry with spanning tests and one-place models and stable
rows for all its classes. The conclusion is `HasClasses`. The exceptional
set can depend on the case.
