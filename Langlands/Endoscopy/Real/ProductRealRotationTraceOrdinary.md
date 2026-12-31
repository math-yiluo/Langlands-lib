# Ordinary averages for the regular elliptic normalization

Fix a rotation model with continuous isomorphism and inverse, a complex chart and a chamber. Use a Haar measure on the norm-one group. For an oriented class $X$, let $c_X$ be `regularSlice` at the chamber's shifted weight and the signs `supportSigns` of $X$. On the open regular elliptic locus $L$ these are the intrinsic Weyl entries. Write $A_{X,v}$ for `traceAverage` with the mirror action and a nonzero vector $v$ in the chosen representative of $X$.

The set `regularAverageTests` consists of families $\kappa_X$ of smooth compactly supported tests with support in $L$ and $\int \kappa_X c_X=1$. Given such a family, `MatchesRegularAverages` requires for every $X$ and every such $v$ that

* $A_{X,v}(\kappa_X,\cdot)$ admits a global density on all tests,
* for tests $f$ supported in $L$ one has $A_{X,v}(\kappa_X,f)=\int f c_X$.

Assume a stable orthogonal section matching discrete data, independent frame forms, a preconnected Cartan subgroup and the Cartan positive system hypothesis. Stability forces the last weight to vanish, so the shifted weight vanishes at the distinguished index. Each $c_X$ is continuous on $L$ and nonzero there modulo almost everywhere equality. Applying `unitPairingTests_nonempty` class by class gives `regularAverageTests_nonempty`.

For orthogonal blocks, full signs and row extensions, `existsUnique_realizesRegular_ordinary_iff` proves that the two conditions on the averages are equivalent to a unique family of lifts satisfying `RealizesRegular`. The proof derives the ordered presentation and the bijection of classes with sign labels from the parameter assumptions. Then `realizesRegular_iff` gives the separate trace restrictions. These imply the prescribed averages for every nonzero vector. Conversely, start with `rowLifts_nonempty`, choose one nonzero vector per class and apply `matchesLocalAverage_iff` to recover a lift with the required restriction. Transport back by `liftEquiv` and use `existsUnique_realizesRegular_shifted_iff` for uniqueness. This reduction leaves the density and the supported integral identity to be proved for the ordinary averages.
