# Step 3 of order reduction: the local class, the local functor and the globalised functor

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step3Globalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`localClass n m` is the subclass of `BOClass n m` (`1 ≤ m`, `dim X ≤ n`, `max-ord I ≤ m`) of triples admitting a global smooth hypersurface of maximal contact at mark m. The dimension and order bounds and existence of contact survive pullback along a coproduct of open immersions. Over a field of characteristic zero, every point of a triple of `BOClass n m` lies in the image of an open-immersion coproduct from a local triple (`exists_isPullbackOf_localClass`). The conditions `dim X ≤ n`, `BOClass n m` and `localClass n m` are closed under finite disjoint unions (`closedUnderSigma_hasDimLE`, `closedUnderSigma_boClass`, `closedUnderSigma_localClass`); for the dimension, each nonempty piece of an equidimensional union has the union's relative dimension. `globalizationData_localClass` packages the cover conditions, and `localCoversFibreClosed_localClass` checks the local class on fibre products of covers by stability under these pullbacks.

`localFunctor` chooses a hypersurface of maximal contact and takes the corresponding sequence from the supplied boundary-clearing data. `localFunctor_seq` proves that any such choice gives the same value. Its compatibility with smooth surjections follows by using the pulled-back hypersurface on the source. `Hironaka.BO.functor` then descends this assignment to all triples in `BOClass n m` using the globalization theorem for coproducts of open immersions. `functor_seq_localClass` identifies its value with the specified maximal-contact construction whenever a global contact divisor exists.

The class bounds the dimension by `dim X ≤ n`, where [Kol07, Theorem 103] has `dim X = n`; the results on maximal contact are applied at each triple's own dimension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step3Globalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
