# Character coordinates from finite families of simple modules

Arthur, *A stable trace formula III*, §9, p. 131, uses independence of irreducible characters to compare the coefficients of *A stable trace formula I*, §7, pp. 97–101, (7.9)–(7.11). The domain can include characters outside ordinary discrete support. This module gives a sufficient criterion for independence at one infinitesimal character without a unitarity assumption.

## The trace on a subspace of level tests

For a site `X` and an index set `α`, a `TraceBlock X α` specifies a subspace of the projected tests at one finite level. `push` extends its elements by the prescribed outside units. There is a surjective linear map from that subspace to a complex algebra `R`. One can use the image algebra when the simultaneous image of the operators is a unital algebra. The map need only be linear.

Each active index gives a finite-dimensional simple `R`-module and distinct indices give inequivalent modules. The active set is finite. `form` takes the ordinary matrix trace of the algebra action without dividing by the dimension, and is zero outside the active set. By `FiniteSimpleTrace.exists_action_projection`, an element of the algebra acts as the identity on one chosen module and as zero on the others. Lifting it to the subspace yields `isolate`, since the trace of the identity is the positive dimension.

## Passage to projected adelic tests

`TraceCover` requires a family of such subspaces with three properties.

* Each pair of projected adelic tests is represented on one common subspace.
* Each index is active on some subspace.
* Tests with equal extensions give equal traces at every index, including the zero values outside the active sets.

`value` takes these traces in any representation of a test. Its support lies in the chosen finite active set. Agreement makes the result independent of the representative, and common representatives give linearity of `eval`. To prove `independent`, specialize the vanishing sum to the extension of the isolating test for each index. Only that term remains.

`Diagram.Parameters.extensionOfTraceCover` takes an embedding of the ordinary support at a label and comparison of the block traces with `DiscreteSystem.Level.value` there. The latter uses the central projection, component measures and lifts of the ordinary discrete trace in *A stable trace formula I*, §3, p. 40, (3.6). The extension agreement follows by representing each projected tuple at a level and applying the comparison. The construction does not establish the existence of such a cover or identify its indices with Arthur's enlarged domain.
